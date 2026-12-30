# Purity invariant (design spec §5): the gen-merge library (./lib) is nixpkgs-lib-free — it is the
# REPLACEMENT for `lib.evalModules` + `lib.types`-merge, so it must never CALL them. The property
# checked is the absence of a nixpkgs tether token over the domain stated under Scope below. What
# this library's inputs are is `flake.nix`'s to declare — this suite reads that file only as source
# text to scan, enumerates no inputs, and asserts nothing about their purity. A stray
# `lib.`/`lib.types`/`evalModules`/`nixpkgs` in the library source fails CI.
#
# NB gen-merge legitimately DEFINES `mkOption`/`mkOptionType`/`mkMerge` (its own API — the nixpkgs
# replacements), so those bare tokens are NOT forbidden; only the nixpkgs TETHER is. `evalModules`
# is safe to forbid — it is not an infix of gen-merge's own `evalModuleTree`.
#
# Scope: lib/**.nix + the root flake.nix + default.nix. NOT ci/ (the harness + the oracle's
# reference side legitimately use nixpkgs.lib).
{ genPrelude, lib, ... }:
let
  libDir = ../../lib;

  stripComments =
    text:
    lib.concatStringsSep "\n" (
      map (line: lib.head (lib.splitString "#" line)) (lib.splitString "\n" text)
    );

  # ★ THE STRIP'S PREMISE, asserted rather than assumed. `stripComments` cuts each line at a comment
  # marker, and that cut is sound only while the `#` it cuts at stands OUTSIDE a string literal.
  # Where it does not, live code is truncated to the end of that line and every cell below goes
  # blind on what was removed, with no signal at all — a green suite over source nothing scanned.
  #
  # The predicate asks the strip ITSELF where it cut: `stripComments` of a single line is exactly
  # the text before that line's cut. It then asks whether that text closed every double quote it
  # opened, an odd count meaning the cut stands inside a string. Deriving it from `stripComments`
  # rather than restating the cut rule is what keeps premise and strip from drifting apart when one
  # of them is edited, and it is why one block serves both strip families in this ecosystem.
  #
  # It is LINE-LOCAL and so cannot conclude about string content that spans lines — an indented
  # multi-line string block. Those files are declared as a list of their own by
  # `test-strip-premise-multiline-strings` rather than trusted in silence.
  countQuotes = s: (lib.length (lib.splitString "\"" s)) - 1;
  cutIsInString =
    line:
    let
      kept = stripComments line;
    in
    kept != line && lib.mod (countQuotes kept) 2 == 1;

  # premiseBreaches : [ { name; text; } ] -> [ "file:line" ]. A breach is reported at its line as
  # well as its file, because what it says is that one particular line's code was truncated.
  premiseBreaches =
    srcs:
    lib.concatMap (
      src:
      lib.concatLists (
        lib.imap1 (i: line: lib.optional (cutIsInString line) "${src.name}:${toString i}") (
          lib.splitString "\n" src.text
        )
      )
    ) srcs;

  # walk : string -> path -> [ { name; path; } ], `name` being `prefix` extended by the entry's
  # position in the tree. The label a red CI prints is the whole product of a failing cell, and a
  # `toString` of the path value renders the store copy the flake is evaluated from
  # (`/nix/store/<hash>-source/lib/default.nix`) — a file no reader can open in their own checkout,
  # whose hash moves on any unrelated edit. Same shape as gen-link's and gen-graph's, deliberately.
  walk =
    prefix: dir:
    lib.concatLists (
      lib.mapAttrsToList (
        entry: type:
        if type == "directory" then
          walk "${prefix}${entry}/" (dir + "/${entry}")
        else if lib.hasSuffix ".nix" entry then
          [
            {
              name = "${prefix}${entry}";
              path = dir + "/${entry}";
            }
          ]
        else
          [ ]
      ) (builtins.readDir dir)
    );

  # ★ THE READ AND THE STRIP ARE SEPARATE STAGES, one `readFile` per file feeding both. The premise
  # cell has to speak about the RAW text, which is only a value once the strip stops happening inside
  # the read; and `sources` is then a total per-element function of `rawSources` — the name passes
  # through, the code is the strip of the text — so pinning either one pins the other, and the cells
  # over each COMPOSE instead of hoping two independent reads of the same tree agree.
  raw =
    entries:
    map (e: {
      inherit (e) name;
      text = builtins.readFile e.path;
    }) entries;

  strip =
    entries:
    map (e: {
      inherit (e) name;
      code = stripComments e.text;
    }) entries;

  rawSources = raw (walk "lib/" libDir) ++ [
    {
      name = "flake.nix";
      text = builtins.readFile ../../flake.nix;
    }
    {
      name = "default.nix";
      text = builtins.readFile ../../default.nix;
    }
  ];

  sources = strip rawSources;

  # The nixpkgs / module-system tether. gen-merge's own API names are intentionally absent.
  forbidden = [
    "nixpkgs"
    # The BOUNDARY: any nixpkgs lib call at all. The named `lib.X` entries below are kept for
    # the sharper message they give on a red, not because they bound the invariant.
    "lib."
    "lib.types"
    "lib.mkOption"
    "lib.mkMerge"
    "lib.evalModules"
    "evalModules"
    "{ lib }"
    "{ lib,"
  ];

  # scan : [ { name; code; } ] -> [ "file: 'tok'" ]. Factored out of `violations` so the detector
  # cell below runs THE SAME call over the same source list with one entry appended, rather than a
  # second copy of the predicate that could drift from this one.
  #
  # ★ THE LIVE COUNTERPART TO `forbidden`, AND HERE IT IS THE SAME NAME UNDER THE OTHER
  # QUALIFICATION. This suite's header already states the duality: gen-merge legitimately DEFINES
  # `mkOption`/`mkOptionType`/`mkMerge` — they ARE the nixpkgs replacements this library exists to
  # be — so the list above bans `lib.mkOption` and leaves the bare token alone. That makes bare
  # `mkOption` the exact positive dual of a ban written three lines up, rather than a token picked
  # because it happened to be present.
  #
  # The ecosystem's usual choice — `prelude` — was MEASURED AND REJECTED here, as was `builtins`:
  # each occurs in all nine sources, so a list over either would be the manifest again under a second
  # name, restating membership and asserting nothing about content. The five sources outside this
  # list are the ones that declare no options: the three helper modules and the two root entries.
  # That exclusion is what gives the assertion its teeth — the expected list is a PROPER SUBSET of
  # the manifest, so a read returning one fixed text for every file lands outside it either way:
  # without the token the list collapses toward empty, with it the list swells to every source.
  liveToken = "mkOption";
  liveReads = map (src: src.name) (lib.filter (src: genPrelude.hasInfix liveToken src.code) sources);

  scan =
    srcs:
    lib.concatMap (
      src:
      map (tok: "${src.name}: '${tok}'") (lib.filter (tok: genPrelude.hasInfix tok src.code) forbidden)
    ) srcs;

  # The files whose text is nixpkgs' own, served verbatim: documentation the docs walker renders, which
  # names `nixpkgs` and `evalModules` in prose. Each is exempt BY NAME and holds strings only
  # (`test-exempt-files-hold-strings-only`), so no call can hide in one.
  exempt = [ "lib/module-own-text.nix" ];
  scanLibrary = srcs: scan (lib.filter (s: !lib.elem s.name exempt) srcs);

  violations = scanLibrary sources;
in
{
  flake.tests.purity.test-library-source-is-nixpkgs-free = {
    expr = violations;
    expected = [ ];
  };

  # What the cell above is a statement ABOUT. Its `[ ]` is produced just as readily by a scan that
  # reads the wrong tree, or no tree, as by a library that is clean, and neither the detector cell
  # below nor a guard on the source list's SIZE can tell those apart — the first never touches
  # `sources`, and the second answers a question about how many rather than which. The library tree
  # is small and its membership is a deliberate surface, so it is written down. A new library file
  # then arrives as a RED that has to be read, rather than being absorbed silently.
  #
  # WHAT IT IS SILENT ON: content. A read handing every entry one fixed string satisfies this cell
  # exactly, and no cell here sees that; the membership half is what this one carries.
  flake.tests.purity.test-scan-subject-is-the-library-tree = {
    expr = map (s: s.name) sources;
    expected = [
      "lib/carries-text.nix"
      "lib/contribution-relation.nix"
      "lib/default.nix"
      "lib/definition-text.nix"
      "lib/instance.nix"
      "lib/interface.nix"
      "lib/linkset.nix"
      "lib/lint.nix"
      "lib/module-own-text.nix"
      "lib/modules.nix"
      "lib/positions.nix"
      "lib/priority.nix"
      "lib/safe-route.nix"
      "lib/types-allowlist.nix"
      "lib/types-link.nix"
      "lib/types.nix"
      "lib/undeclared-text.nix"
      "flake.nix"
      "default.nix"
    ];
  };

  # And that those labels carry their files' text. The manifest above pins membership and is silent
  # on content: a read that handed every entry one fixed string would satisfy it exactly, and a live
  # `lib.mkMerge` sitting in the real library file would pass through every other cell here at exit
  # 0. This is the same shape as the manifest — an exact list, not a count — asked of a token that is
  # genuinely present rather than genuinely absent, so the reads are shown to carry this
  # repository's source and not a constant. A count-preserving swap, one member's bytes replaced by
  # another file's, leaves the manifest cell GREEN and reds this one.
  flake.tests.purity.test-scan-reads-are-live = {
    expr = liveReads;
    expected = [
      "lib/instance.nix"
      # The import refusal names the door the caller invoked, `mkOptionType`.
      "lib/interface.nix"
      "lib/modules.nix"
      "lib/priority.nix"
      "lib/types.nix"
    ];
  };

  # The detector has teeth, and it grows them on the real subject: the scan runs over exactly the
  # source list the cell above asserts, with one synthetic entry appended. So the firing is proven by
  # the same call that reports the tree clean, and the expectation states both halves at once — the
  # library contributes nothing and the planted tether contributes precisely this.
  #
  # The expectation is the violation LIST, not merely that one was produced: a detector that fires on
  # the wrong token, or whose `file: 'tok'` message has decayed into something a reader cannot act on
  # off a red CI, is broken in the way that matters and a bare non-emptiness check would pass it. The
  # synthetic entry is never written to disk, and its label is bracketed so it cannot be read as one
  # of the repo-root-relative paths it now sits beside. Its trailing comment names `nixpkgs`, which
  # the strip removes — so this cell also fails if the strip stops running.
  flake.tests.purity.test-detector-catches-injected-violation = {
    expr = scanLibrary (
      sources
      ++ [
        {
          name = "<injected>";
          code = stripComments "  foo = lib.types.str; # comment mentioning nixpkgs is stripped";
        }
      ]
    );
    expected = [
      "<injected>: 'lib.'"
      "<injected>: 'lib.types'"
    ];
  };

  # ★ THE PREMISE HOLDS OF THE TEXT THAT WAS ACTUALLY SCANNED. This is an absence claim over text
  # read from disk and it is NOT non-vacuous on its own: its expectation is `[ ]`, which an emptied
  # or constant subject satisfies exactly as a sound corpus does — a scan of nothing breaches no
  # premise. What arms it is the subject-pinning asserted over this same `rawSources` read, together
  # with the live control below for the predicate itself; green here means the premise holds of the
  # text those cells pin, and nothing more.
  flake.tests.purity.test-strip-premise-holds = {
    expr = premiseBreaches rawSources;
    expected = [ ];
  };

  # And the predicate is capable of saying no. Its subject is a literal written inside this cell
  # rather than anything on disk, so it is UNSEVERABLE from the tree and establishes exactly that the
  # test discriminates an in-string `#` from an ordinary trailing comment — it says nothing whatever
  # about what the cell above was pointed at, and it is NOT that cell's arming. Both directions ride
  # in one expectation: line 1 must be caught and line 2 must not, so a predicate stuck at either
  # constant reds here. The literal cuts under BOTH strip families in this ecosystem — its `#` is
  # whitespace-preceded, so a comment-start strip cuts there too and the control cannot go dead by
  # being pasted into a repository whose strip is the other one.
  flake.tests.purity.test-strip-premise-scan-is-live = {
    expr = premiseBreaches [
      {
        name = "<in-string-hash>";
        text = ''
          url = "a b # c";
          x = 1; # an ordinary trailing comment
        '';
      }
    ];
    expected = [ "<in-string-hash>:1" ];
  };

  # Pin both single-line separators. Any further indented string in the decoder must be read.
  flake.tests.purity.test-strip-premise-multiline-strings = {
    expr = lib.concatMap (
      src:
      if src.name == "lib/safe-route.nix" then
        map (line: src.name + ": " + line) (
          lib.filter (genPrelude.hasInfix "''") (lib.splitString "\n" src.text)
        )
      else
        lib.optional (genPrelude.hasInfix "''" src.text) src.name
    ) rawSources;
    expected = [
      "lib/module-own-text.nix"
      "lib/safe-route.nix:       parts = b.split ''\",\"'' (mask body);"
      "lib/safe-route.nix:     if b.concatStringsSep ''\",\"'' (map (b.replaceStrings raw codes) steps) != body then null else steps"
      "lib/undeclared-text.nix"
    ];
  };

  # The exemption is by name and reaches no other file. A tether planted in a sibling library file (the
  # other one carrying ported nixpkgs text) reds through the same call that reports the tree clean, and
  # the exempt file, scanned without its exemption, carries the tokens the exemption is for: it is
  # load-bearing, not a name on a list.
  flake.tests.purity.test-exemption-is-by-name-only = {
    expr = {
      planted = scanLibrary (
        map (
          s:
          if s.name == "lib/undeclared-text.nix" then
            s // { code = s.code + "\n  x = nixpkgs.lib.foo;"; }
          else
            s
        ) sources
      );
      exemptScanned = scan (lib.filter (s: lib.elem s.name exempt) sources);
    };
    expected = {
      planted = [
        "lib/undeclared-text.nix: 'nixpkgs'"
        "lib/undeclared-text.nix: 'lib.'"
      ];
      exemptScanned = [
        "lib/module-own-text.nix: 'nixpkgs'"
        "lib/module-own-text.nix: 'evalModules'"
      ];
    };
  };

  # An exempt file is an attrset of strings and nothing else.
  flake.tests.purity.test-exempt-files-hold-strings-only = {
    expr = map (
      n:
      let
        v = import (../.. + "/${n}");
      in
      builtins.isAttrs v && lib.all builtins.isString (lib.attrValues v)
    ) exempt;
    expected = [ true ];
  };
}
