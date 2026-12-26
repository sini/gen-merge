{
  genMerge,
  modulesShLib,
  nixpkgsLib,
  ...
}:
let
  run =
    engine: select: value:
    let
      result =
        (engine.evalModules {
          modules = [
            (
              { lib, ... }:
              let
                t = lib.types;
                base = t.enum [
                  "a"
                  "b"
                ];
                copy = base // {
                  verify = v: if v == "a" then "rejected by the copy" else null;
                };
                completed = genMerge.types.defineType copy;
                checked = t.addCheck base (v: v != "a");
                # This stand-in delegates to attrsOf but its functor cannot rebuild over a new child.
                wrap =
                  el:
                  let
                    a = t.attrsOf el;
                  in
                  lib.mkOptionType {
                    name = "dagOf";
                    inherit (a) check merge emptyValue;
                    getSubOptions = p: el.getSubOptions (p ++ [ "<name>" ]);
                    inherit (el) getSubModules;
                    substSubModules = m: wrap (el.substSubModules m);
                    functor = (t.defaultFunctor "dagOf") // {
                      wrapped = el;
                    };
                    nestedTypes.elemType = el;
                  };
              in
              {
                options.o = lib.mkOption {
                  type = select {
                    inherit
                      t
                      copy
                      completed
                      checked
                      wrap
                      ;
                  };
                };
                config.o.k = value;
              }
            )
          ];
        }).config.o;
    in
    builtins.deepSeq result result;
  stock = x: x.t.nullOr (x.t.attrsOf x.checked);
in
{
  raw = run modulesShLib (x: x.t.nullOr (x.wrap x.copy));
  completed = run modulesShLib (x: x.t.nullOr (x.wrap x.completed));
  direct = run modulesShLib (x: x.wrap x.copy);
  genDirect = run modulesShLib (x: x.t.attrsOf x.completed);
  genNested = run modulesShLib (x: x.t.nullOr (x.t.attrsOf x.completed));
  stockReference = run nixpkgsLib stock;
  stockBridge = run modulesShLib stock;
  stockWrapped = run modulesShLib (x: x.t.nullOr (x.wrap x.checked));
}
