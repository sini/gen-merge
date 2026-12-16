# The definitions a refusal lists: one "- In `file': value" line each, in the layout of nixpkgs' `showDefs`. Every
# reader imports it inside its refusal, so nothing here is read on a success path.
#
# BUILDING THE TEXT NEVER READS A VALUE FURTHER THAN THE REFUSAL HAD: an abort in it could not be caught, where the
# refusal can (ADR-0025 item 1). So a scalar prints and anything holding more is named by its kind. A LIST is named
# here and never handed to the shared renderer, whose string-list arm reads every element, and a STRING is quoted here
# as `toJSON` quotes it, which aborts on one that is not UTF-8. A file name is any value a module states, so one
# `toString` would abort on is named by its kind too.
#
# `listed` is the definitions the refusal read and found at fault, or `{ merged; rejects ?; }` where its verdict was
# over all of `merged` together: it may have read none of them, and no one of several is known to be at fault, so
# each is named by its file alone. `rejects` is a check the refusal asked of each in turn, stopping at the first
# rejected: that one prints, those before it were accepted and are left out, and those after it were never asked.
# A sole definition is the one at fault and prints, the one value the text may be first to read: where the type's own
# merge never read it (a `merge` ignoring its definitions), one that aborts when read aborts the refusal.
let
  # `toJSON`'s escapes, the short forms first, for `"`, `\` and U+0001 to U+001F
  escapes =
    map (c: "\\${c}") [
      "\""
      "\\"
      "b"
      "f"
      "n"
      "r"
      "t"
    ]
    ++ builtins.genList (
      i:
      "\\u00${toString ((i + 1) / 16)}${
        builtins.substring ((i + 1) - (i + 1) / 16 * 16) 1 "0123456789abcdef"
      }"
    ) 31;
  characters = map (e: builtins.fromJSON "\"${e}\"") escapes;
in
prelude: listed:
let
  defs = listed.merged or listed;
  quoted = s: "\"${builtins.replaceStrings characters escapes s}\"";
  value =
    v:
    if builtins.isString v then
      quoted v
    else if builtins.isList v then
      "<a list>"
    else
      prelude.renderValue v;
  file =
    f:
    if
      builtins.isList f || builtins.isFunction f || builtins.isAttrs f && !(f ? outPath || f ? __toString)
    then
      value f
    else
      toString f;
  named = d: "\n- In `${file (d.file or "<unknown-file>")}'";
  valued = d: "${named d}: ${value d.value}";
  fromRejected =
    ds:
    if listed.rejects (builtins.head ds) then
      valued (builtins.head ds) + prelude.concatMapStrings named (builtins.tail ds)
    else
      fromRejected (builtins.tail ds);
in
if !(listed ? merged) || builtins.length defs == 1 then
  prelude.concatMapStrings valued defs
else if listed ? rejects then
  fromRejected defs
else
  prelude.concatMapStrings named defs
