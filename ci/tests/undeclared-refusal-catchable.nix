# den-hoag-3o8ak: the undeclared-option refusal stays a named, catchable refusal (ADR-0025 item 1)
# when the misplaced value holds a member that aborts. Printing that member, as nixpkgs' `showDefs`
# does, turns the refusal into an uncatchable abort that a caller's own `tryEval` cannot stop; this
# engine prints a set or a list by its kind, so the member is never forced.
#
# Each cell reads a declared option beside an undeclared `x` under `tryEval`, on this engine and on
# the replacement bar's bridge (`modules-sh-lib.nix`, the stock surface). A red here is the whole test
# process aborting. The live control is the same evaluation with `x` removed: it serves the option.
{
  genMerge,
  modulesShLib,
  ...
}:
let
  engines = {
    gen = mods: (genMerge.evalModuleTree { } mods).config;
    bridge = mods: (modulesShLib.evalModules { modules = mods; }).config;
  };
  libs = {
    gen = genMerge;
    bridge = modulesShLib;
  };
  decl = L: {
    _file = "/virtual/decl.nix";
    options.y = L.mkOption {
      type = L.types.str;
      default = "s";
    };
  };
  read =
    e: mods:
    let
      r = builtins.tryEval (
        let
          c = engines.${e} mods;
        in
        builtins.deepSeq c.y c.y
      );
    in
    if r.success then r.value else "<refused>";
  values = {
    abortInSet = {
      v = abort "PRINTED";
    };
    abortInList = [ (abort "LISTEL") ];
    missingAttrInSet = {
      v = ({ }).nope;
    };
    printable = {
      v = 1;
    };
  };
  cells =
    e:
    builtins.mapAttrs (
      _: v:
      read e [
        (decl libs.${e})
        {
          _file = "/virtual/a.nix";
          config.x = v;
        }
      ]
    ) values
    // {
      control = read e [ (decl libs.${e}) ];
    };
  expected = {
    abortInSet = "<refused>";
    abortInList = "<refused>";
    missingAttrInSet = "<refused>";
    printable = "<refused>";
    control = "s";
  };
in
{
  flake.tests.undeclared-refusal-catchable = {
    test-an-aborting-member-is-refused-not-aborted-gen = {
      expr = cells "gen";
      inherit expected;
    };
    test-an-aborting-member-is-refused-not-aborted-bridge = {
      expr = cells "bridge";
      inherit expected;
    };
  };
}
