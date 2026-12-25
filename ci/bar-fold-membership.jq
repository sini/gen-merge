# Match the first event after any runner prefix. An unattributed change blocks every bar.
foreach inputs as $raw (null;
  ($raw | match("(modules-sh|nixos-bar|hm-bar|fp-bar): (evaluator |[0-9]+ (cells, register|assertions))|(MISSING|UNBASELINED) .*") // null) as $event
  | if $event == null then {stage}
    elif $event.captures[0].string == null then {stage, line: $event.string}
    elif $event.captures[1].string == "evaluator " then {stage: $event.captures[0].string}
    else {}
    end;
  select(.line != null and (.stage == null or .stage == $bar))
  | "\(input_filename): \(.line)"
)
