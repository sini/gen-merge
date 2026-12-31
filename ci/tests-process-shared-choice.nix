# Use the actual guard with a terminal merge returning an empty list.
# Varying the number of instances separates helper creation from discharge.
{ pkgs }:
let
  cut =
    sep: text:
    let
      xs = pkgs.lib.splitString sep text;
    in
    assert builtins.length xs == 2;
    xs;
  src = builtins.readFile ../lib/interface.nix;
  choose = builtins.head (
    cut "\n  # Does `p` hold" (builtins.elemAt (cut "\n  eitherChosen =\n" src) 1)
  );
  guard = builtins.head (
    cut "\n      attrListVerified =\n" (builtins.elemAt (cut "\n      judgedBelow =\n" src) 1)
  );
  judged = builtins.head (
    cut "\n    };\n    verifiedMerge = {\n" (builtins.elemAt (cut "\n      judged =\n" src) 1)
  );
in
pkgs.writeText "tests-process-shared-choice.nix" ''
  { arm, genPreludeSrc, chainK, ... }:
  let
    prelude = import (genPreludeSrc + "/lib");
    inherit (builtins) elemAt isAttrs head map isList isFunction length;
    isV2 = t: (t.merge or { }) ? v2;
    eitherChosen = ${choose}
    replacesVerify = _: false;
    guardedVerify = _: e: v: if e == null then v else throw "unexpected verify";
    frontierOf = e: e.front or [];
    sameValue.foreignForwarding.listOf = { forward = "elemType"; level = true; };
    make = _: let
      rebuildClosed.guard = {
        module = _: false;
        copy = _: false;
        judged = ${builtins.replaceStrings [ "./priority.nix" ] [ "${../lib/priority.nix}" ] judged}
      };
      judgedBelow = ${guard}
    in judgedBelow;
    ty = i: { name = "listOf"; functor.name = "listOf"; front = [{ name = "int"; }]; nestedTypes.elemType = { name = "int"; }; inherit i; };
    wrap = factory: i: factory (ty i) { merge.v2 = _: { value = []; }; };
    fixed = make 0;
    shared = wrap fixed 0;
    get = i: if arm == "fresh" then wrap (make i) i else if arm == "distinct" then wrap fixed i else shared;
    value = {
      override = { _type = "override"; priority = 50; content = []; };
      merge = { _type = "merge"; contents = [[]]; };
      order = { _type = "order"; priority = 500; content = []; };
      conditional = { _type = "if"; condition = true; content = []; };
    }.''${arm} or [];
    one = i: ((get i).merge.v2 {
      loc = [ (toString i) ];
      defs = [{ inherit value; file = "test"; }];
    }).value;
    vs = builtins.genList one (builtins.fromJSON chainK);
  in if builtins.all (x: x == []) vs then length vs else throw "unexpected guard result"
''
