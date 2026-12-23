# A file module declaring one option, imported by its path's text (`../stock-path-string-import.nix`).
{ lib, ... }:
{
  options.x = lib.mkOption {
    type = lib.types.int;
    default = 1;
  };
}
