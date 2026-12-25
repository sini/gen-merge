# UNBASELINED has no register entry to join against. Use the log's stage instead.
# Standalone logs may omit headers. Never discard an unattributed membership change.
foreach inputs as $raw (null;
  ($raw | sub("^([^\\t]*\\t[^\\t]*\\t)?[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9:.]+Z "; "")) as $line
  | (if $line | test("^(modules-sh|nixos-bar|hm-bar|fp-bar): evaluator ") then
       {stage: ($line | split(":")[0])}
     elif $line | test("^(modules-sh|nixos-bar|hm-bar|fp-bar): [0-9]+ (cells, register|assertions)") then
       {}
     else
       {stage, line: $line}
     end);
  select((.stage == null or .stage == $bar) and ((.line // "") | test("^(MISSING|UNBASELINED) ")))
  | "\(input_filename): \(.line)"
)
