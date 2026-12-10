# A stock option type stating no `verify`, imported through the published `mkOptionType`, returns with its own
# `rebuildClosed.below` verdicts carried (`rebuildClosed.keep`), so a walk from an import above reads them rather than
# re-walking the tree below. These cells pin what the carrier must not change: a `//` copy that replaces the carried
# slot is walked again, the key forces no slot the walk does not read, and past the walk's fuel the answer is the
# unbounded fold's on both directions (an incoherent return below: refused, as raw is; an owed copy below: served, as
# main serves). Each reading is S (served, the definition evaluated), R (refused) or the value served.
# Red: with the carried verdict read whatever slot the record now declares, `test-a-copy-replacing-the-carried-slot`
# reads `copied = false`; with the key comparing every slot, `test-the-key-forces-no-slot-the-walk-skips` aborts on its
# planted throw; with the stop removed (every import walked afresh), the fuel-edge cells read the old exhaustion answers
# (`at` d = 33: S; `owed` e = 32: R).
{ genMerge, nixpkgsLib, ... }:
let
  gm = genMerge;
  gt = gm.types;
  nl = nixpkgsLib;
  np = nl.types;
  inherit (builtins)
    any
    attrValues
    deepSeq
    isAttrs
    isList
    toJSON
    tryEval
    ;
  gs = gt.submodule {
    key = "stock-host-carried-verdict-gs";
    options.a = gm.mkOption {
      type = gt.int;
      default = 0;
    };
    options.b = gm.mkOption {
      type = gt.int;
      default = 0;
    };
  };
  hasN = n: v: v == n || isAttrs v && any (hasN n) (attrValues v) || isList v && any (hasN n) v;
  copy =
    t:
    t
    // {
      check = v: t.check v && !(hasN 3 v);
      verify = v: if hasN 2 v then "stock-host-carried-verdict: verify rejects 2" else null;
    };
  # M3's witness: `deriveType`'s return over a stock copy states the incoherence the copy declared
  H = gm.deriveType { } "stock-host-carried-verdict" (copy (np.attrsOf gs));
  # served value of the definition `{ n = { a = 1; }; }`, at depth j
  wv = j: v: if j == 0 then v else { k = wv (j - 1) v; };
  # nixpkgs' `lib.evalModules` over `ty` with the definition `v`: R, S (= `s`) or the value
  read =
    ty: v: s:
    let
      ev =
        (nl.evalModules {
          modules = [
            { options.x = nl.mkOption { type = ty; }; }
            { x = v; }
          ];
        }).config.x;
      o = tryEval (deepSeq ev ev);
    in
    if !o.success then
      "R"
    else if o.value == s then
      "S"
    else
      toJSON o.value;
  # M3's arm took the import (it returns the rebuilt record, which states no `typeMergeRel`)
  fired = t: !(t ? typeMergeRel);
  # the witness host under `d` further imports, one at every level
  atChain =
    imp: d:
    let
      host = imp (np.either H np.int);
      wrap = j: if j == 0 then host else imp (np.attrsOf (wrap (j - 1)));
    in
    read (wrap d) (wv d { n.a = 1; }) (
      wv d {
        n = {
          a = 1;
          b = 0;
        };
      }
    );
  # the witness beside an owed copy (`replacesVerify`) under `e` imports; the value enters the witness
  owedChain =
    e:
    let
      wrapB = j: if j == 0 then copy (np.attrsOf gs) else gm.mkOptionType (np.attrsOf (wrapB (j - 1)));
      ty = gm.mkOptionType (np.either H (np.either (wrapB e) np.int));
      f = tryEval (fired ty);
    in
    {
      out = read ty { n.a = 1; } {
        n = {
          a = 1;
          b = 0;
        };
      };
      fired = if f.success then f.value else "refused";
    };
  R = gm.mkOptionType (np.attrsOf np.int);
in
{
  flake.tests.stock-host-carried-verdict = {
    # A `//` copy of a carrying return that replaces the element it declares no longer matches the carried slot, so
    # the walk descends into the new element and M3 fires as it does over the element imported fresh.
    test-a-copy-replacing-the-carried-slot = {
      expr =
        let
          C =
            if R ? carries then
              R
              // {
                carries = R.carries // {
                  element = H;
                };
              }
            else
              R
              // {
                nestedTypes = R.nestedTypes // {
                  elemType = H;
                };
                elemType = H;
              };
        in
        {
          fresh = fired (gm.mkOptionType (np.either H np.int));
          copied = fired (gm.mkOptionType (np.either C np.int));
          plain = fired (gm.mkOptionType (np.either R np.int));
        };
      expected = {
        fresh = true;
        copied = true;
        plain = false;
      };
    };
    # The key compares the one slot `declaredWrapped` reads; a slot it does not read stays unforced.
    test-the-key-forces-no-slot-the-walk-skips = {
      expr = fired (
        gm.mkOptionType (
          np.either (R // { nestedTypes = throw "stock-host-carried-verdict: nestedTypes forced"; }) np.int
        )
      );
      expected = false;
    };
    # Past the walk's fuel (32) the incoherent return below is still read: refused, as raw refuses it.
    test-fuel-edge-incoherent-below = {
      expr = {
        d32 = atChain gm.mkOptionType 32;
        d33 = atChain gm.mkOptionType 33;
        raw33 = atChain (t: t) 33;
      };
      expected = {
        d32 = "R";
        d33 = "R";
        raw33 = "R";
      };
    };
    # Past the walk's fuel the owed copy below is still read, so M3 stays off and the union serves, as main serves:
    # the unbounded fold's answer, where a fresh walk's exhaustion `false` would fire M3 at e = 32.
    test-fuel-edge-owed-copy-below = {
      expr = {
        e31 = owedChain 31;
        e32 = owedChain 32;
        e33 = owedChain 33;
      };
      expected = {
        e31 = {
          out = "S";
          fired = false;
        };
        e32 = {
          out = "S";
          fired = false;
        };
        e33 = {
          out = "R";
          fired = "refused";
        };
      };
    };
  };
}
