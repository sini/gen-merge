# THE SERVED ORDINALS of a declaration that states `modIndex` (`mergeDefsRichWith`, lib/modules.nix, carries
# this record on its provenance record under that key, and `serveOptions` serves it on the option record).
# `definitionModules` is aligned with `definitionsWithLocations`: entry i is the ordinal of the module that
# declared definition i (the `modIndex` gen-merge's declaration anchor reads), `null` for the declared
# default. It re-runs the merge's discharge, override and order passes over the definitions tagged with
# their ordinals: a property's discharge keeps its definition's tag, and the override and order passes keep
# a winner's record, so it is aligned by construction, and only a read of it runs it. The ordinals rise in
# the order the definitions are served: module order in a submodule, its reverse at an evaluation's root,
# as nixpkgs orders definitions, so a reader orders the definitions of one tree by the module that declared
# them. A field nixpkgs' option record lacks (ADR-0039, a declared difference). Its own file, imported only
# where a declaration asks, so an evaluation that asks for nothing parses none of its names.
deps: mode: rawDefs: {
  definitionModules =
    let
      tagged =
        builtins.concatMap
          (d: map (x: x // { modIndex = d.modIndex or null; }) (deps.dischargeIn d.file d.value))
          (
            if mode.coreShortCircuit then
              map (d: if deps.isCoreValue d.value then d // { value = d.value.values; } else d) rawDefs
            else
              rawDefs
          );
      won = deps.filterOverrides tagged;
    in
    map (w: w.modIndex) (
      if builtins.any (w: (w.value._type or null) == "order") won then deps.sortProperties won else won
    );
}
