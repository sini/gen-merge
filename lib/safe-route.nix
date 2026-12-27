let
  b = builtins;
  # Decode two shared tables on demand. Backslash and quote come first,
  # then b/t/n/f/r and the remaining U+0001..001F in code point order.
  codes = builtins.fromJSON "[\"\\\\\\\\\", \"\\\\\\\"\", \"\\\\b\", \"\\\\t\", \"\\\\n\", \"\\\\f\", \"\\\\r\", \"\\\\u0001\", \"\\\\u0002\", \"\\\\u0003\", \"\\\\u0004\", \"\\\\u0005\", \"\\\\u0006\", \"\\\\u0007\", \"\\\\u000b\", \"\\\\u000e\", \"\\\\u000f\", \"\\\\u0010\", \"\\\\u0011\", \"\\\\u0012\", \"\\\\u0013\", \"\\\\u0014\", \"\\\\u0015\", \"\\\\u0016\", \"\\\\u0017\", \"\\\\u0018\", \"\\\\u0019\", \"\\\\u001a\", \"\\\\u001b\", \"\\\\u001c\", \"\\\\u001d\", \"\\\\u001e\", \"\\\\u001f\"]";
  raw = builtins.fromJSON "[\"\\\\\", \"\\\"\", \"\\b\", \"\\t\", \"\\n\", \"\\f\", \"\\r\", \"\\u0001\", \"\\u0002\", \"\\u0003\", \"\\u0004\", \"\\u0005\", \"\\u0006\", \"\\u0007\", \"\\u000b\", \"\\u000e\", \"\\u000f\", \"\\u0010\", \"\\u0011\", \"\\u0012\", \"\\u0013\", \"\\u0014\", \"\\u0015\", \"\\u0016\", \"\\u0017\", \"\\u0018\", \"\\u0019\", \"\\u001a\", \"\\u001b\", \"\\u001c\", \"\\u001d\", \"\\u001e\", \"\\u001f\"]";
  # Mask escaped backslashes and quotes together before looking for boundaries.
  marks = map (i: b.elemAt raw i) [
    7
    8
  ];
  mask = b.replaceStrings (b.genList (i: b.elemAt codes i) 2) marks;
  decode = b.replaceStrings (marks ++ b.tail (b.tail codes)) raw;
in
group:
if group == "freeform" then
  [ ]
else
  let
    len = b.stringLength group;
  in
  if len < 4 || b.substring 0 2 group != "[\"" || b.substring (len - 2) 2 group != "\"]" then
    null
  else
    let
      body = b.substring 2 (len - 4) group;
      parts = b.split ''","'' (mask body);
      steps = map decode (b.filter b.isString parts);
    in
    if b.concatStringsSep ''","'' (map (b.replaceStrings raw codes) steps) != body then null else steps
