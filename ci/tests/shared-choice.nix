{
  modulesShLib,
  nixpkgsLib,
  interface,
  ...
}:
let
  lib = modulesShLib;
  t = lib.types;
  read =
    l: type: value:
    (l.evalModules {
      modules = [
        { options.o = l.mkOption { inherit type; }; }
        { config.o = value; }
      ];
    }).config.o;
  # The box annotates its merge call. Its open member accepts that annotation,
  # but the unmodified listOf member below it accepts only loc and defs.
  bare =
    l:
    let
      s = l.types;
      wrap =
        type:
        type
        // {
          merge = type.merge // {
            v2 = { loc, defs, ... }: type.merge.v2 { inherit loc defs; };
          };
        };
      annotate =
        type:
        type
        // {
          merge = type.merge // {
            v2 = args: type.merge.v2 (args // { note = 1; });
          };
        };
      inner = wrap (s.either (s.listOf s.int) s.str);
      box = s.listOf inner;
      tagged = box // {
        functor = box.functor // {
          type = p: s.listOf (annotate p.elemType);
        };
      };
      r = s.either tagged (s.attrsOf r);
    in
    read l (removeAttrs r [ "functor" ]) [ [ 7 ] ];
  plain =
    name: check:
    t.mkOptionType {
      inherit name check;
      merge = _: defs: (builtins.head defs).value;
    };
  member =
    name: admits:
    t.mkOptionType {
      inherit name;
      check = {
        isV2MergeCoherent = true;
        __functor = _: admits;
      };
      merge = {
        __functor =
          self: loc: defs:
          (self.v2 { inherit loc defs; }).value;
        v2 = { loc, defs }: {
          headError = if builtins.all (d: admits d.value) defs then null else { message = name; };
          value = (builtins.head defs).value;
          valueMeta = { };
        };
      };
    };
  choose =
    left: right: value:
    let
      tree = t.oneOf [
        (t.either left right)
        (t.attrsOf tree)
        (t.listOf tree)
      ];
      co = t.coercedTo (t.listOf tree) (xs: { language = xs; }) (t.addCheck tree builtins.isAttrs);
    in
    (read lib co { x = value; }).x;
  # Supply the terminal value independently of admission. This reaches the
  # guard even when an ordinary either would already have refused the input.
  guarded =
    left: right:
    let
      copy = right // {
        verify = _: "selected right";
      };
      co = t.coercedTo t.str (_: 7) (t.either left copy);
      held =
        interface.homedAt
          {
            stock = true;
            __toString = _: "evalModuleTree";
          }
          [ "o" ]
          (
            co
            // {
              merge = co.merge // {
                v2 = _: {
                  value = 7;
                  headError = null;
                };
              };
            }
          );
    in
    (held.merge.v2 {
      loc = [ "o" ];
      defs = [
        {
          file = "input";
          value = 7;
        }
      ];
    }).value;
  # The empty list forces element alignment without forcing a member.
  aligned =
    value:
    let
      co = t.coercedTo t.str (_: [ ]) (t.listOf veto);
      held =
        interface.homedAt
          {
            stock = true;
            __toString = _: "evalModuleTree";
          }
          [ "o" ]
          (
            co
            // {
              merge = co.merge // {
                v2 = _: {
                  value = [ ];
                  headError = null;
                };
              };
            }
          );
    in
    (held.merge.v2 {
      loc = [ "o" ];
      defs = [
        {
          file = "input";
          inherit value;
        }
      ];
    }).value;
  miss = v: !(builtins.tryEval (builtins.deepSeq v true)).success;
  yes = member "yes" builtins.isInt;
  no = member "no" builtins.isString;
  poison = member "later" (v: if builtins.isInt v then throw "unexpected right admission" else false);
  veto = yes // {
    verify = v: if v == 7 then "selected member" else null;
  };
  p = plain "number" builtins.isInt;
  q = plain "text" builtins.isString;
  # `a` holds an int copy on the coercion side, judged at the definition itself
  coerced =
    values:
    (lib.evalModules {
      modules = [
        {
          options.o = lib.mkOption {
            type = t.coercedTo (t.listOf t.int) (_: { }) (
              t.attrsOf (t.coercedTo (t.int // { verify = v: if v == 7 then "seven" else null; }) toString t.str)
            );
          };
        }
      ]
      ++ map (v: { config.o.a = v; }) values;
    }).config.o.a;
  nullable = read lib (
    t.coercedTo t.str (_: 7) (t.nullOr (t.int // { verify = v: if v == 8 then null else "judged"; }))
  );
  located = yes // {
    merge = yes.merge // {
      v2 =
        { loc, defs }:
        yes.merge.v2 { inherit loc defs; }
        // {
          headError = if loc == [ "o" ] then null else { message = "location"; };
        };
    };
  };
  serves = expr: {
    inherit expr;
    expected = 7;
  };
  refuses = expr: {
    expr = miss expr;
    expected = true;
  };
in
{
  flake.tests.shared-choice = {
    test-genbare = {
      expr = bare lib;
      expected = [ [ 7 ] ];
    };
    test-stockbare = {
      expr = bare nixpkgsLib;
      expected = [ [ 7 ] ];
    };
    test-plain-first = serves (choose p poison 7);
    test-plain-second = serves (choose q p 7);
    test-plain-second-verify = refuses (
      choose q (p // { verify = v: if v == 7 then "selected plain" else null; }) 7
    );
    test-plain-miss = refuses (choose q q 7);
    test-v2-first = serves (choose yes poison 7);
    test-v2-second = serves (choose no yes 7);
    test-v2-miss = refuses (choose no no 7);
    test-guard-plain-first = serves (guarded p poison);
    test-guard-plain-right = refuses (guarded q p);
    test-guard-plain-miss = serves (guarded q q);
    test-guard-v2-first = serves (guarded yes poison);
    test-guard-v2-right = refuses (guarded no yes);
    test-guard-v2-miss = serves (guarded no no);
    test-plain-alignment = {
      expr = aligned [ ];
      expected = [ ];
    };
    test-wrapped-alignment = {
      expr = aligned (lib.mkForce [ ]);
      expected = [ ];
    };
    test-guard-location = serves (guarded located yes);
    test-forced-definition-judged = refuses (coerced [ (lib.mkForce 7) ]);
    test-ordered-definition-judged = refuses (coerced [ (lib.mkOrder 500 7) ]);
    test-overridden-definition-unjudged = {
      expr = coerced [
        (lib.mkDefault 7)
        8
      ];
      expected = "8";
    };
    test-null-or-judges-its-value = refuses (nullable 7);
    test-null-or-passes-null = {
      expr = nullable null;
      expected = null;
    };
    test-mixed = serves (choose no p 7);
    test-selected-verify = refuses (choose veto no 7);
    test-wrapped-verify = refuses (choose veto no (lib.mkForce 7));
    test-wrapped-second = serves (choose no yes (lib.mkIf true 7));
  };
}
