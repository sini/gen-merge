# The rejected definitions of a type mismatch, as nixpkgs' `showDefs` lists them: one "- In `file': value"
# line each, after the caller's `Definition values:`. Every site imports it inside its `throw` (or a
# `headError` message only a `throw` reads), so nothing here is read on a success path.
#
# A value that aborts uncatchably while it prints aborts the refusal, as in nixpkgs; the two contexts
# name its option and file in the trace.
#
# Printing never reads a definition further than the refusal had, unless it is the rejected one. `listed` says what
# the refusal read:
#   a list               the definitions it rejected, having asked its check of every one: each prints;
#   { merged; }          it judged them taken together, and may have read none (nixpkgs' `coercedTo` hands its final
#                        type definitions nothing has read): each is named by its file alone;
#   { merged; discharged; }  the same over the engine's own passes, which read each value but an ordered one (the sort
#                        unwraps that unread and marks it with `priority`): a scalar they read prints too;
#   { merged; refuses; } it asked `refuses` of each in turn and stopped at the first rejected: that one prints, those
#                        before it were accepted and are left out, and those after it, never asked, are named by file.
# A sole definition is the one at fault, so it prints.
prelude: showOption: loc: listed:
let
  given = listed.merged or listed;
  stopped = i: if listed.refuses (builtins.elemAt given i) then i else stopped (i + 1);
  first = if listed ? refuses then stopped 0 else 0;
  defs = prelude.genList (i: builtins.elemAt given (first + i)) (builtins.length given - first);
  prints =
    i: d:
    !(listed ? merged)
    || builtins.length given == 1
    || listed ? refuses && i == 0
    ||
      listed ? discharged && !(d ? priority) && !(builtins.isAttrs d.value) && !(builtins.isList d.value);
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
      prelude.imap0 (
        i: d:
        if builtins.any (n: builtins.elem n synthetic) (loc ++ [ (d.file or null) ]) || !(prints i d) then
          "\n- In `${toString (d.file or "<unknown-file>")}'"
        else
          builtins.addErrorContext "while evaluating a definition from `${toString (d.file or "<unknown-file>")}'" (
            text.showDef d
          )
      ) defs
    )
  )
