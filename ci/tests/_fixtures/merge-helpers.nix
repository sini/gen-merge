{ evalRequest, genMerge }:
let
  inherit (genMerge) mkOption;
  inherit (genMerge) mkOptionType;
  inherit (genMerge) mkIf;
  inherit (genMerge) mkDefault;
  inherit (genMerge) mkForce;
  inherit (genMerge) listOf;
  inherit (genMerge) attrsOf;
  t = genMerge.types;
  cfg = args: (evalRequest args).config;
in
{
  inherit
    attrsOf
    cfg
    listOf
    mkDefault
    mkForce
    mkIf
    mkOption
    mkOptionType
    t
    ;
}
