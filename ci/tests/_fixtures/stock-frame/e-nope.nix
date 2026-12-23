# A file module reading a formal no caller supplies (`../../../tests-process-stock-cells.nix`, `stock-frame-*`).
{ lib, nope, ... }:
{
  options.r = lib.mkOption { default = nope; };
}
