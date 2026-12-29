{ seamSrc }:
{
  arm,
  libSrc,
  genPreludeSrc,
  genIdentitySrc,
  genGraphSrc,
  genTypesSrc,
  genAlgebraSrc,
  genMemoSrc,
  genScopeSrc,
  nixpkgsSrc,
  ...
}:
let
  N = import "${nixpkgsSrc}/lib";
  L = import seamSrc {
    orig = N;
    inherit
      libSrc
      genPreludeSrc
      genIdentitySrc
      genGraphSrc
      genTypesSrc
      genAlgebraSrc
      genMemoSrc
      genScopeSrc
      ;
  };
  lib = if arm == "one-record-stock" then N else L;
  field = lib.mkOption {
    type = lib.types.int;
    default = 0;
  };
  sub = lib.types.submodule {
    options = {
      x = field;
      r = field;
    };
  };
  result = lib.evalModules {
    modules = [
      ({ config, options, ... }: {
        options.lax = lib.mkOption {
          type = lib.types.bool;
          default = options.p.type.name == "unique";
        };
        options.p = lib.mkOption {
          type = lib.types.uniq sub // {
            check = if config.lax then (_: true) else (x: !(x ? r));
          };
        };
        config.p.x = 1;
      })
    ];
  };
  t = L.types;
  own = type: { options.p = L.mkOption { inherit type; }; };
  publish = type: (L.evalModules { modules = [ (own type) ]; }).options.p.type;
  poison = type: type // { check = throw "PC"; };
  noRebuild = type: type // { substSubModules = _: null; };
  tag = publish (poison (t.attrTag { a = L.mkOption { type = sub; }; }));
  # Deliberately pass unwrapped modules to the second substitution.
  ss2 =
    (L.evalModules {
      modules = [
        (own (tag.substSubModules tag.getSubModules))
        { config.p.a.x = 1; }
      ];
    }).config.p;
  foreign = t.submoduleWith {
    modules = [
      {
        options = {
          x = field;
          r = field;
        };
      }
    ];
    shorthandOnlyDefinesConfig = true;
    description = "SO";
  };
  joined =
    (L.evalModules {
      modules = [
        (own (
          (t.uniq (t.submodule { options.y = field; }))
          // {
            verify = v: if (v.r or 0) == 7 then "VETO" else null;
          }
        ))
        (own (publish (poison (t.uniq (noRebuild foreign)))))
      ];
    }).options.p.type;
  docs = L.optionAttrSetToDocList (joined.getSubOptions [ "p" ]);
  element = publish (
    t.uniq (noRebuild (poison (t.functionTo (sub // { check = v: (v.r or 0) != 7; }))))
  );
  readers = {
    inherit ss2;
    doc = map (x: x.name) docs;
    elt = builtins.mapAttrs (_: y: builtins.attrNames y) element.nestedTypes;
  };
  caught = builtins.substring 0 4 arm == "try-";
  name = if caught then builtins.substring 4 3 arm else arm;
  demand = builtins.deepSeq readers.${name} true;
in
if arm == "one-record-stock" || arm == "one-record-demand" then
  result.config.p
else if caught then
  (builtins.tryEval demand).success
else
  demand
