# The records `canNest`'s readings separate, shared by the cells that read its walk (`cannest-walk.nix` pins its
# answers, `cannest-readings.nix` compares it with `declaredWrapped` live): `sub`, a gen nesting type; `npDeep k x`, `x`
# `k` levels below nixpkgs' `listOf`; and the shapes, by name.
{ genMerge, nixpkgsLib }:
let
  gm = genMerge;
  t = gm.types;
  np = nixpkgsLib.types;
  sub = t.submodule { options.x = gm.mkOption { type = t.int; }; };
  npSub = np.submodule { options.x = nixpkgsLib.mkOption { type = np.int; }; };
  json =
    let
      v =
        np.nullOr (
          np.oneOf [
            np.bool
            np.int
            np.str
            (np.attrsOf v)
            (np.listOf v)
          ]
        )
        // {
          description = "JSON value";
        };
    in
    v;
  leaf = np.str;
  shapes = {
    # `elemType` alone: no roles in `nestedTypes`, no `carries`
    elemLeaf = leaf // {
      elemType = np.int;
    };
    elemNesting = leaf // {
      elemType = sub;
    };
    elemDeep = leaf // {
      elemType = np.listOf (np.listOf np.int);
    };
    elemJson = leaf // {
      elemType = json;
    };
    elemThrows = leaf // {
      elemType = throw "cannest-walk: elemType";
    };
    # list-valued roles
    listRoleLeaves = leaf // {
      nestedTypes.members = [
        np.int
        np.str
      ];
    };
    listRoleNesting = leaf // {
      nestedTypes.members = [
        np.int
        sub
      ];
    };
    listRoleEmpty = leaf // {
      nestedTypes.members = [ ];
    };
    listRoleMixed = leaf // {
      nestedTypes = {
        a = np.int;
        b = [
          (np.listOf np.str)
          np.int
        ];
      };
    };
    # a record evaluating its own roles (nixpkgs' submodule), with a role it leaves unread
    ownRolesUnread = npSub // {
      nestedTypes.elemType = sub;
    };
    # a module set stated with no payload `modules`: its roles are read
    gsmNoPayload = leaf // {
      getSubModules = [ ];
      nestedTypes.elemType = sub;
    };
    gsmThrows = leaf // {
      getSubModules = throw "cannest-walk: getSubModules";
      nestedTypes.elemType = np.int;
    };
    # `carries`, hand-built (no held answer): an element, and a positional list
    carriesNesting = leaf // {
      carries.element = sub;
    };
    carriesList = leaf // {
      carries.alternatives = [
        np.int
        (np.listOf np.str)
      ];
    };
    carriesNotSet = leaf // {
      carries = "x";
    };
    # `nestedTypes` that is not an attribute set, or throws
    nestedString = leaf // {
      nestedTypes = "x";
    };
    nestedNull = leaf // {
      nestedTypes = null;
    };
    nestedThrows = leaf // {
      nestedTypes = throw "cannest-walk: nestedTypes";
    };
    roleThrows = leaf // {
      nestedTypes.elemType = throw "cannest-walk: role";
    };
    roleThrowsSecond = leaf // {
      nestedTypes = {
        a = np.listOf np.int;
        b = throw "cannest-walk: second role";
      };
    };
    # the stock shapes
    npLeaf = leaf;
    npSubmodule = npSub;
    npListOfStr = np.listOf np.str;
    npEitherSub = np.either np.str sub;
    jsonValue = json;
    genAttrsOfSub = t.attrsOf sub;
  };
  npDeep = k: x: if k == 0 then x else npDeep (k - 1) (np.listOf x);
in
{
  inherit shapes sub npDeep;
}
