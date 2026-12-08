# The refusal of a `carries' gen cannot read: type `name' states it, and its reader asked at `role'.
# One text for every site that refuses it (`roleOf`, `importedWrapped`, `joinRenames`,
# `evalModuleTreeWith`'s and `mkSubmodule`'s submodule, and the `listOf`, `attrsOf`, `nullOr`,
# `either` and `postFold` recarries). Each site imports it inside its `throw`, so nothing here is
# read on a success path.
name: role:
"gen-merge: the option type `${name}' states a `carries' gen cannot read at `${role}': `carries' "
+ "states by role what a type carries (`element', `alternatives' or `moduleSet'), as an attribute "
+ "set its constructor writes beside its `recarry' and its fold, so a `carries' stated by hand (a "
+ "`//' over a constructed type, or a descriptor's own) must state the role its readers ask for. "
+ "Build the type with its constructor over what it should carry, or state `carries' and `recarry' "
+ "together in `types.mkType'"
