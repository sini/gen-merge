let
  line = d: rest: "\n- In `${toString (d.file or "<unknown-file>")}'${rest}";
in
{
  inherit line;
  # A list element can abort even when the outer list is known to conflict.
  values =
    prelude: defs:
    builtins.concatStringsSep "" (
      map (
        d: line d ": ${if builtins.isList d.value then "<a list>" else prelude.renderValue d.value}"
      ) defs
    );
  uniqueAdvice =
    t:
    if (t.name or null) == "unique" then
      ". For the standard uniqueness rule, replace each foreign uniqueness wrapper with genMerge.types.uniq type or genMerge.types.unique { message = …; } type. Addresses require native nesting throughout. Other opaque merges can still prevent them."
    else
      "";
}
