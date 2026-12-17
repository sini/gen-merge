# EVERY REFUSAL SITE REACHED INSIDE A UNION'S MEMBERSHIP TEST. The first member of a nixpkgs union is a `verify` copy of a gen
# submodule. The test folds the definition at a path made up for it and catches the refusal of leaf `a`, so the next
# member serves: text built there may read nothing the refusal had not, and may cost a served element nothing.
#
# `kinds`: a leaf's declared types, one refusal site each, with a `value` the leaf refuses. `definitions`: that value as it
# stands, beside one unread or unprintable, not UTF-8, or from a file nothing can name. `passes`: the definitions the
# union serves past; under any other one the copy is taken, or the refusal itself reads what aborts.
{ gm, nl }:
let
  t = gm.types;
  n = nl.types;
  unreadable = abort "read";
  notUtf8 = builtins.substring 0 1 "é";
  # what `_file = (builtins.unsafeGetAttrPos name set).file` is where the attribute has no position
  noPosition = (builtins.unsafeGetAttrPos "absent" { }).file;
  never = _: false;
  ver = accepts: type: type // { verify = v: if accepts v then null else "rejected"; };
  first = nl.mkOptionType {
    name = "first";
    merge = _: defs: (builtins.head defs).value;
  };
  whole = nl.mkOptionType {
    name = "whole";
    merge = _: _: "whole";
  };
  imported = file: a: _: {
    imports = [
      {
        _file = file;
        inherit a;
      }
    ];
  };
  stated = file: value: { a = nl.mkDefinition { inherit file value; }; };
  kinds = {
    gen-leaf = {
      types = [ t.str ];
      value = 3;
      passes = [
        "file-abort"
        "file-null"
        "file-real"
        "file-rec"
        "file-set"
        "file-u8"
        "inside"
        "inside-list"
        "inside-tag"
        "ordered"
        "plain"
        "u8-list"
      ];
    };
    gen-leaf-never = {
      types = [ (t.typedef' "never" (_: "never")) ];
      value = 3;
      passes = [
        "bare"
        "file-abort"
        "file-null"
        "file-real"
        "file-rec"
        "file-set"
        "file-u8"
        "inside"
        "inside-list"
        "inside-tag"
        "ordered"
        "plain"
        "u8"
        "u8-list"
        "u8-two"
        "unread"
        "unread-two"
      ];
    };
    np-leaf = {
      types = [ n.str ];
      value = 3;
      passes = [
        "file-real"
        "file-u8"
        "inside"
        "inside-list"
        "inside-tag"
        "ordered"
        "plain"
        "u8-list"
        "u8-two"
      ];
    };
    np-enum-empty = {
      types = [ (n.enum [ ]) ];
      value = 3;
      passes = [
        "file-real"
        "file-u8"
        "inside"
        "inside-list"
        "inside-tag"
        "ordered"
        "plain"
        "u8"
        "u8-list"
        "u8-two"
        "unread"
        "unread-two"
      ];
    };
    np-never = {
      types = [ (n.addCheck n.raw never) ];
      value = 3;
      passes = [
        "file-real"
        "file-u8"
        "inside"
        "inside-list"
        "inside-tag"
        "ordered"
        "plain"
        "u8"
        "u8-list"
        "u8-two"
        "unread"
        "unread-two"
      ];
    };
    gen-checked = {
      types = [ (n.addCheck t.str never) ];
      value = "x";
      passes = [
        "file-real"
        "file-u8"
        "inside"
        "inside-list"
        "inside-tag"
        "ordered"
        "plain"
        "u8"
        "u8-list"
        "u8-two"
      ];
    };
    gen-container = {
      types = [ (t.listOf t.str) ];
      value = 3;
      passes = [
        "file-real"
        "file-u8"
        "inside"
        "inside-tag"
        "ordered"
        "plain"
        "u8"
        "u8-two"
      ];
    };
    gen-element = {
      types = [ (t.listOf t.str) ];
      value = [ 3 ];
      passes = [
        "inside"
        "inside-tag"
        "u8"
        "u8-two"
      ];
    };
    gen-submodule = {
      types = [ (t.submodule { }) ];
      value = 3;
      passes = [
        "file-real"
        "file-u8"
        "inside-list"
        "ordered"
        "plain"
        "u8"
        "u8-list"
        "u8-two"
      ];
    };
    gen-union = {
      types = [ (t.either t.str t.bool) ];
      value = 3;
      passes = [
        "file-real"
        "file-u8"
        "inside"
        "inside-list"
        "inside-tag"
        "ordered"
        "plain"
        "u8-list"
        "u8-two"
      ];
    };
    gen-nullor = {
      types = [ (t.nullOr t.str) ];
      value = 3;
      passes = [
        "file-abort"
        "file-null"
        "file-real"
        "file-rec"
        "file-set"
        "file-u8"
        "inside"
        "inside-list"
        "inside-tag"
        "ordered"
        "plain"
        "u8-list"
      ];
    };
    stated-merge = {
      types = [ (t.typedef { merge = _: ds: (builtins.head ds).value; } "tally" builtins.isString) ];
      value = 3;
      passes = [
        "file-real"
        "file-u8"
        "inside"
        "inside-list"
        "inside-tag"
        "ordered"
        "plain"
        "u8-list"
        "u8-two"
      ];
    };
    np-v2 = {
      types = [ (n.listOf n.str) ];
      value = 3;
      passes = [
        "file-real"
        "file-u8"
        "ordered"
        "plain"
        "u8"
        "u8-two"
      ];
    };
    np-union = {
      types = [ (n.either n.str n.bool) ];
      value = 3;
      passes = [
        "file-real"
        "file-u8"
        "ordered"
        "plain"
        "u8-list"
        "u8-two"
      ];
    };
    lifted = {
      types = [ (n.addCheck (n.lazyAttrsOf n.raw) never) ];
      value = { };
      passes = [
        "file-real"
        "file-u8"
        "ordered"
        "plain"
        "u8"
        "u8-list"
        "u8-two"
      ];
    };
    lifted-gen = {
      types = [ (n.addCheck (t.attrsOf t.raw) never) ];
      value = { };
      passes = [
        "file-real"
        "file-u8"
        "inside"
        "inside-list"
        "inside-tag"
        "ordered"
        "plain"
        "u8"
        "u8-list"
        "u8-two"
      ];
    };
    redeclared = {
      types = [
        (n.addCheck (n.lazyAttrsOf n.raw) never)
        (n.lazyAttrsOf n.raw)
      ];
      value = { };
      passes = [
        "file-abort"
        "file-null"
        "file-real"
        "file-rec"
        "file-set"
        "file-u8"
        "inside"
        "inside-tag"
        "ordered"
        "plain"
        "u8"
        "u8-list"
        "u8-two"
      ];
    };
    redeclared-gen = {
      types = [
        (n.addCheck t.str never)
        t.str
      ];
      value = "x";
      passes = [
        "file-real"
        "file-u8"
        "inside"
        "inside-list"
        "inside-tag"
        "ordered"
        "plain"
        "u8"
        "u8-list"
        "u8-two"
      ];
    };
    redeclared-el = {
      types = [
        (n.attrsOf (n.addCheck (n.lazyAttrsOf n.raw) never))
        (n.attrsOf (n.lazyAttrsOf n.raw))
      ];
      value = {
        k = { };
      };
      passes = [
        "u8"
        "u8-list"
        "u8-two"
      ];
    };
    copy-merged = {
      types = [ (t.defineType (ver never (n.lazyAttrsOf n.raw))) ];
      value = { };
      passes = [
        "bare"
        "file-abort"
        "file-null"
        "file-real"
        "file-rec"
        "file-set"
        "file-u8"
        "inside"
        "inside-list"
        "inside-tag"
        "ordered"
        "plain"
        "u8"
        "u8-list"
        "u8-two"
        "unread"
        "unread-two"
      ];
    };
    copy-plain = {
      types = [ (ver never first) ];
      value = 3;
      passes = [
        "bare"
        "file-abort"
        "file-null"
        "file-real"
        "file-rec"
        "file-set"
        "file-u8"
        "inside"
        "inside-list"
        "inside-tag"
        "ordered"
        "plain"
        "u8"
        "u8-list"
        "u8-two"
        "unread"
        "unread-two"
      ];
    };
    copy-in-np = {
      types = [ (n.nullOr (t.defineType (ver never (n.lazyAttrsOf n.raw)))) ];
      value = { };
      passes = [
        "file-abort"
        "file-null"
        "file-real"
        "file-rec"
        "file-set"
        "file-u8"
        "inside"
        "inside-list"
        "inside-tag"
        "ordered"
        "plain"
        "u8"
        "u8-list"
        "u8-two"
      ];
    };
    coerced = {
      types = [ (n.coercedTo n.int (x: { inherit x; }) (ver never (n.lazyAttrsOf n.raw))) ];
      value = 3;
      passes = [
        "file-abort"
        "file-null"
        "file-real"
        "file-rec"
        "file-set"
        "file-u8"
        "inside"
        "inside-tag"
        "ordered"
        "plain"
        "u8"
        "u8-list"
        "u8-two"
      ];
    };
    tagged = {
      types = [ (n.attrTag { k = nl.mkOption { type = ver never (n.lazyAttrsOf n.raw); }; }) ];
      value = {
        k = { };
      };
      passes = [
        "inside"
        "inside-list"
        "u8"
        "u8-list"
        "u8-two"
      ];
    };
    tagged-v1 = {
      types = [ (n.attrTag { k = nl.mkOption { type = ver never n.attrs; }; }) ];
      value = {
        k = { };
      };
      passes = [
        "inside"
        "inside-list"
        "u8"
        "u8-list"
        "u8-two"
      ];
    };
    tagged-redecl = {
      types = [
        (n.attrTag { k = nl.mkOption { type = ver never (n.lazyAttrsOf n.raw); }; })
        (n.attrTag { k = nl.mkOption { type = n.lazyAttrsOf n.raw; }; })
      ];
      value = {
        k = { };
      };
      passes = [
        "inside"
        "inside-list"
        "u8"
        "u8-list"
        "u8-two"
      ];
    };
    attr-list = {
      types = [ (n.attrListOf (ver never (n.lazyAttrsOf n.raw))) ];
      value = [ { k = { }; } ];
      passes = [
        "bare"
        "file-abort"
        "file-null"
        "file-real"
        "file-rec"
        "file-set"
        "file-u8"
        "inside"
        "inside-list"
        "inside-tag"
        "ordered"
        "plain"
        "u8"
        "u8-list"
        "u8-two"
        "unread"
        "unread-two"
      ];
    };
    conflict = {
      types = [ t.str ];
      value = nl.mkMerge [
        "x"
        "y"
      ];
      passes = [
        "file-real"
        "file-rec"
        "file-set"
        "file-u8"
        "inside"
        "inside-list"
        "inside-tag"
        "ordered"
        "plain"
        "u8-list"
      ];
    };
    conflict-int = {
      types = [ n.int ];
      value = nl.mkMerge [
        1
        2
      ];
      passes = [
        "file-real"
        "file-u8"
        "inside"
        "inside-list"
        "inside-tag"
        "ordered"
        "plain"
        "u8"
        "u8-list"
        "u8-two"
      ];
    };
  };
  definitions = {
    plain = v: { a = v; };
    ordered = v: { a = nl.mkAfter v; };
    unread = _: { a = nl.mkAfter unreadable; };
    unread-two = v: {
      a = nl.mkMerge [
        (nl.mkBefore v)
        (nl.mkAfter unreadable)
      ];
    };
    bare = _: { a = unreadable; };
    inside = _: { a.x = unreadable; };
    inside-list = _: { a = [ unreadable ]; };
    inside-tag = _: { a.k.x = unreadable; };
    u8 = _: { a = notUtf8; };
    u8-two = v: {
      a = nl.mkMerge [
        notUtf8
        v
      ];
    };
    u8-list = _: { a = [ notUtf8 ]; };
    file-null = imported noPosition;
    file-abort = imported unreadable;
    file-real = imported "real.nix";
    file-rec = stated unreadable;
    file-set = stated { };
    file-u8 = stated notUtf8;
  };
  union =
    kind:
    n.oneOf [
      (t.defineType (
        t.submodule { imports = map (type: { options.a = gm.mkOption { inherit type; }; }) kind.types; }
        // {
          verify = v: if v.a == 20 then "a must not be 20" else null;
        }
      ))
      n.int
      whole
    ];
  read =
    type: value:
    (gm.evalModuleTree { } [
      { options.o = gm.mkOption { inherit type; }; }
      {
        _file = "d.nix";
        config.o = value;
      }
    ]).config.o;
  chosenPast =
    count:
    read (t.attrsOf (t.either (t.defineType (ver never (n.attrsOf n.int))) t.raw)) (
      builtins.listToAttrs (
        builtins.genList (i: {
          name = "k${toString i}";
          value = {
            a = i;
          };
        }) count
      )
    );
  # One option declared twice, its element an enum each declaration widens beside a submodule, and a check stated over one of
  # them. The join is asked whether it already holds the value, at a path made up for that: a value it holds is served past
  # the check, whatever its leaf `a` then refuses.
  statedBy = {
    add-check = type: n.addCheck type never;
    define-type = type: t.defineType (type // { check = never; });
    mk-option-type = type: gm.mkOptionType (type // { check = never; });
    types-mk-option-type = type: t.mkOptionType (type // { check = never; });
  };
  widened =
    stating: attrs: leaf:
    let
      member =
        name:
        attrs (n.either (n.enum [ name ]) (t.submodule { options.a = gm.mkOption { type = leaf; }; }));
    in
    [
      (stating (member "a"))
      (member "b")
    ];
  unheld = {
    file-null = {
      leaf = t.str;
      value = definitions.file-null 3;
    };
    unread = {
      leaf = ver never t.str;
      value = definitions.unread null;
    };
    nothing-admitted = {
      leaf = n.enum [ ];
      value = definitions.unread null;
    };
    plain = {
      leaf = t.str;
      value = definitions.plain 3;
    };
  };
in
{
  inherit kinds;
  # for each way to state the check, whether the option is served under gen's engine and under nixpkgs'
  servedWidened = builtins.mapAttrs (
    _: stating:
    builtins.mapAttrs (
      _:
      { leaf, value }:
      builtins.concatMap
        (
          attrs:
          let
            modules =
              mkOption:
              map (type: { options.o = mkOption { inherit type; }; }) (widened stating attrs leaf)
              ++ [ { config.o.k = value; } ];
          in
          map (config: (builtins.tryEval (builtins.seq config.o true)).success) [
            (gm.evalModuleTree { } (modules gm.mkOption)).config
            (nl.evalModules { modules = modules nl.mkOption; }).config
          ]
        )
        [
          n.attrsOf
          t.attrsOf
        ]
    ) unheld
  ) statedBy;
  # each passing definition, at the union, inside a `nullOr` and as an element
  served =
    kind:
    nl.genAttrs kind.passes (
      name:
      let
        definition = definitions.${name} kind.value;
      in
      [
        (read (union kind) definition)
        (read (n.nullOr (union kind)) definition)
        (read (n.attrsOf (union kind)) { k = definition; }).k
      ]
    );
  # `count` elements of every kind whose plain value passes, each served past the refusal; and of a gen union that moves
  # past a member whose merged value its `verify` refuses, reading the refusal's record and not its text
  servedMany =
    count:
    builtins.foldl' (
      total: kind:
      if builtins.elem "plain" kind.passes then
        total
        + builtins.length (
          builtins.filter (v: v == "whole") (
            builtins.attrValues (
              read (n.attrsOf (union kind)) (
                builtins.listToAttrs (
                  builtins.genList (i: {
                    name = "k${toString i}";
                    value = {
                      a = kind.value;
                    };
                  }) count
                )
              )
            )
          )
        )
      else
        total
    ) 0 (builtins.attrValues kinds)
    + builtins.length (builtins.attrNames ((v: builtins.deepSeq v v) (chosenPast count)));
}
