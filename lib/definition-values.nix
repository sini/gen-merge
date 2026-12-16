# The rejected definitions of a type mismatch, as nixpkgs' `showDefs` lists them: one "- In `file': value"
# line each, after the caller's `Definition values:`. Every site imports it inside its `throw` (or a
# `headError` message only a `throw` reads), so nothing here is read on a success path.
#
# A value that aborts uncatchably while it prints aborts the refusal, as in nixpkgs; the two contexts
# name its option and file in the trace.
prelude: showOption: loc: defs:
let
  text = import ./undeclared-text.nix {
    inherit prelude;
    showDefLine = d: rest: "\n- In `${toString (d.file or "<unknown-file>")}'${rest}";
    # `showOption` prints a placeholder segment bare, and an attribute so named is quoted in a value
    escapeIdentifier =
      s:
      if s == "*" || builtins.match "<(.*)>" s != null then
        builtins.replaceStrings [ "$" ] [ "\\$" ] (builtins.toJSON s)
      else
        showOption [ s ];
  };
  # A membership test folds a definition it makes up, at one of these names as both option path and file, and
  # catches the refusal: no reader sees that text, and printing the value could abort the test. The path is
  # read too, since a path or function definition files its own contents under the module's real name.
  synthetic = [
    "<base>"
    "<stock>"
    "<definition>"
  ];
in
builtins.addErrorContext
  "while evaluating the error message for definitions for `${showOption loc}', which are not of its type"
  (
    builtins.concatStringsSep "" (
      map (
        d:
        if builtins.any (n: builtins.elem n synthetic) (loc ++ [ (d.file or null) ]) then
          "\n- In `${toString (d.file or "<unknown-file>")}'"
        else
          builtins.addErrorContext "while evaluating a definition from `${toString (d.file or "<unknown-file>")}'" (
            text.showDef d
          )
      ) defs
    )
  )
