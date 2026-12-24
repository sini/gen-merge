# listToAttrs deduplicates paths inside one footprint. Every occurrence carries the same entry id.
# zipAttrsWith retains one such id per contributing entry, in input order.
prelude: allF:
let
  entryNodes = prelude.imap0 (i: e: rec {
    id = "entry:${toString i}";
    locations = prelude.listToAttrs (
      map (r: {
        name = builtins.toJSON r.path;
        value = id;
      }) e.footprint
    );
  }) allF;
  depMap = builtins.zipAttrsWith (_: ids: ids) (map (e: e.locations) entryNodes);
in
{
  inherit entryNodes depMap;
}
