# gen-merge: a minted record completed under a row, handed to the published `defineType`, comes back as its re-tie
# (`interface.keepStamp`), and `types.nix` `defineType` returns that re-tie as it is: its idempotence question
# (`interface.completedUnderRow`) asks the stamp over the import door's domain only. The unminted row completion,
# `deferredModule`, is the deliberate residue: it keeps the whole-record stamp and comes back as itself, since
# `typeEq` decides an unminted record by `==`. Every row name (the functor names `interface.embeddings` publishes) is
# covered, at N = 1 to 4 declarations in every order of the raw form, both doors and the two doors composed. The
# process cells (`tests-process-cells.nix`, `define-type-knot*`) hold the registry knot this serves.
{ genMerge, interface, ... }:
let
  t = genMerge.types;
  records = {
    attrsOf = {
      r = t.attrsOf t.int;
      defs = [
        { a = 1; }
        { b = 2; }
      ];
    };
    lazyAttrsOf = {
      r = t.lazyAttrsOf t.int;
      defs = [
        { a = 1; }
        { b = 2; }
      ];
    };
    deferredModule = {
      r = t.deferredModule;
      defs = [ { config.a = 1; } ];
    };
    string = {
      r = t.string;
      defs = [ "s" ];
    };
    path = {
      r = t.path;
      defs = [ "/s" ];
    };
    pathLike = {
      r = t.pathLike;
      defs = [ "/s" ];
    };
    enum = {
      r = t.enum "e" [
        "a"
        "b"
      ];
      defs = [ "a" ];
    };
    number = {
      r = t.number;
      defs = [ 1 ];
    };
    eitherIntStr = {
      r = t.either t.int t.str;
      defs = [ 1 ];
    };
  };
  forms = {
    raw = s: s;
    defineType = t.defineType;
    mkOptionType = genMerge.mkOptionType;
    both = s: genMerge.mkOptionType (t.defineType s);
  };
  seqs =
    n:
    if n == 0 then
      [ [ ] ]
    else
      builtins.concatMap (s: map (x: s ++ [ x ]) (builtins.attrNames forms)) (seqs (n - 1));
  served =
    rec': fs:
    let
      e = builtins.tryEval (
        builtins.toJSON
          (genMerge.evalModuleTree { } (
            map (f: { options.x = genMerge.mkOption { type = forms.${f} rec'.r; }; }) fs
            ++ map (v: { x = v; }) rec'.defs
          )).config.x
      );
    in
    if e.success then e.value else "REFUSED";
  # every order departing from the raw form at its N, per record
  departing =
    rec':
    builtins.concatMap
      (
        n:
        let
          raw = served rec' (builtins.genList (_: "raw") n);
        in
        map (builtins.concatStringsSep ".") (builtins.filter (s: served rec' s != raw) (seqs n))
      )
      [
        1
        2
        3
        4
      ];
in
{
  flake.tests.define-type-row-completion = {
    # the population is every row name: RED if a row name has no record here
    test-every-row-name-is-covered = {
      expr = builtins.filter (
        n: !(builtins.elem n (map (r: r.r.functor.name) (builtins.attrValues records)))
      ) (map (e: e.name) (builtins.attrValues interface.embeddings));
      expected = [ ];
    };
    # RED if a door order departs from the raw form's value at its N (the live control: a definition outside
    # the record's domain reads REFUSED through the same reader)
    test-a-row-completion-serves-the-raw-value-through-every-door-order = {
      expr = builtins.mapAttrs (_: departing) records // {
        control = served {
          r = t.string;
          defs = [ 1 ];
        } [ "defineType" ];
      };
      expected = builtins.mapAttrs (_: _: [ ]) records // {
        control = "REFUSED";
      };
    };
    # The published door's output is the same type to `typeEq` as its input and keeps its row. A minted one is
    # its re-tie: it gains only `__staleStamp` (false), and its stamp holds by its own `__typeSelf`. RED at a door
    # returning every row completion as it is (no key added, `==` holds), and on `deferredModule`'s `typeEq` at a
    # door re-tying an unminted one.
    test-a-row-completion-through-defineType-is-its-re-tie = {
      expr = builtins.mapAttrs (
        _: rec':
        let
          x = rec'.r;
          d = t.defineType x;
        in
        {
          row = d.functor.name == x.functor.name;
          typeEq = t.typeEq d x;
          keysAdded = builtins.attrNames (removeAttrs d (builtins.attrNames x));
          keysLost = builtins.attrNames (removeAttrs x (builtins.attrNames d));
          staleStamp = d.__staleStamp or "absent";
          reTied = d.__typeSelf null == d;
          sameAsInput = d == x;
          twiceEqual = t.defineType x == t.defineType x;
        }
      ) records;
      expected =
        builtins.mapAttrs (_: _: {
          row = true;
          typeEq = true;
          keysAdded = [ "__staleStamp" ];
          keysLost = [ ];
          staleStamp = false;
          reTied = true;
          sameAsInput = false;
          twiceEqual = false;
        }) records
        // {
          # the deliberate residue: returned as itself
          deferredModule = {
            row = true;
            typeEq = true;
            keysAdded = [ ];
            keysLost = [ ];
            staleStamp = "absent";
            reTied = true;
            sameAsInput = true;
            twiceEqual = true;
          };
        };
    };
    # A copy of the unminted row completion restating a name-carried field is re-tied by the door, so it is one
    # type with itself and keeps its row and its description. RED at a door returning it as it is: it keeps the
    # stale `__typeSelf` of its base, so `typeEq` refuses it by name.
    test-a-name-carried-copy-of-deferredModule-is-re-tied = {
      expr =
        let
          d = t.defineType (
            t.deferredModule
            // {
              description = "a described module";
            }
          );
          te = builtins.tryEval (t.typeEq d d);
        in
        {
          typeEq = te.success && te.value;
          staleStamp = d.__staleStamp or "absent";
          reTied = d.__typeSelf null == d;
          row = d.functor.name;
          inherit (d) description;
        };
      expected = {
        typeEq = true;
        staleStamp = false;
        reTied = true;
        row = "deferredModuleWith";
        description = "a described module";
      };
    };
  };
}
