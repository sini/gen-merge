# AN AUTHOR'S CHECK BETWEEN UNIONS: who throws first, and what a malformed member is called, below the checks.
#   - a member with no protocol field, below an added check that would reject the value, is the fold's to name.
#   - over several definitions a refusal's words are read left to right, and nothing further down is asked before them.
#   - a checked union dropped after every other member still asks its members' own judgements, and an abort there surfaces.
{ nixpkgsLib, genMerge, ... }:
let
  np = nixpkgsLib.types;
  t = genMerge.types;
  ck = np.addCheck;
  opt =
    type: defs:
    builtins.deepSeq
      (genMerge.evalModuleTree { } (
        [ { options.o = genMerge.mkOption { inherit type; }; } ] ++ map (o: { config.o = o; }) defs
      )).config.o
      null;
  says =
    name: check:
    np.mkOptionType {
      inherit name;
      inherit check;
    };
  thrown = msg: {
    type = "ThrownError";
    inherit msg;
  };
  leaf =
    name: headError:
    np.mkOptionType {
      inherit name;
      check = {
        __functor = _: _: true;
        isV2MergeCoherent = true;
      };
      merge = {
        __functor =
          self: loc: defs:
          (self.v2 { inherit loc defs; }).value;
        v2 = _: {
          inherit headError;
          value = name;
          valueMeta = { };
        };
      };
    };
in
{
  flake.testsError.checked-union = {
    test-malformed-member-below-a-check-that-rejects = {
      expr = opt (t.either (t.either (ck (t.either 5 t.str) (_: false)) t.bool) (says "any" (_: true))) [
        1
      ];
      expectedError = thrown "option `o' is folded through an element type that is a value of type `int', not a type";
    };
    test-first-words-first = {
      expr =
        let
          throwing = name: v: if v == "z" then throw "${name} asked" else name == "right" && v == 1.5;
          member = name: says name (throwing name);
          below = ck (t.either (member "right") t.bool) (_: false);
        in
        opt (t.either (ck (t.either (member "left") below) (_: true)) t.int) [
          "z"
          1.5
        ];
      expectedError = thrown "left asked";
    };
    test-dropped-last-asks-the-judgements-below = {
      expr =
        let
          left = says "left" (v: if v == "z" then throw "left asked" else false);
          refuses = t.nullOr (leaf "refuses" { message = "whole"; });
          aborts = t.nullOr (leaf "aborts" (throw "judged"));
          last = ck (t.either (t.either refuses aborts) t.bool) (_: true);
        in
        opt (t.either left (t.either t.path last)) [
          "z"
          1.5
        ];
      expectedError = thrown "judged";
    };
  };
}
