# A UNION OVER A VERIFY COPY OF A UNION: member `a` is a `defineType` copy of `either int str` whose `verify` rejects 5,
# a value the inner union's own head judgement takes. The member choice asks the copy whole (its head judgement, then
# its verify on the merged value), so 5 is refused by `a` and served by `b`, and 6 is served by `a`. A choice that asked
# the inner union's head judgement alone would pick `a` for 5 and then refuse inside its fold.
{
  genMerge,
  ...
}:
let
  gm = genMerge;
  gt = gm.types;
  copy = gt.defineType (
    (gt.either gt.int gt.str) // { verify = v: if v == 5 then "5 rejected" else null; }
  );
  u = gt.either copy gt.int;
  read =
    ty: defs:
    let
      v =
        (gm.evalModuleTree { } (
          [ { options.x = gm.mkOption { type = ty; }; } ] ++ map (d: { x = d; }) defs
        )).config.x;
      o = builtins.tryEval (builtins.deepSeq v v);
    in
    if o.success then o.value else "REFUSED";
  called =
    ty: defs:
    let
      v = gm.mergeDefs [ "x" ] ty (
        map (d: {
          file = "f";
          value = d;
        }) defs
      );
      o = builtins.tryEval (builtins.deepSeq v v);
    in
    if o.success then o.value else "REFUSED";
in
{
  flake.tests.either-verify-member = {
    # the population: the copy carries its members and a verify, and its inner head judgement takes 5
    test-the-copy-is-a-carrying-verify-copy-whose-inner-judgement-takes-the-set = {
      expr = {
        carries = copy ? carries;
        verify = copy ? verify;
        inner =
          copy.mergeDefs.headJudge
            [ "x" ]
            [
              {
                file = "f";
                value = 5;
              }
            ];
      };
      expected = {
        carries = true;
        verify = true;
        inner = null;
      };
    };
    # its verify on the merged value refuses 5 when the copy is declared alone
    test-the-copy-alone-refuses-what-its-verify-rejects = {
      expr = [
        (read copy [ 5 ])
        (read copy [ 6 ])
      ];
      expected = [
        "REFUSED"
        6
      ];
    };
    test-a-value-the-copy-verify-rejects-is-served-by-the-next-member = {
      expr = [
        (read u [ 5 ])
        (called u [ 5 ])
      ];
      expected = [
        5
        5
      ];
    };
    test-a-value-the-copy-verify-accepts-is-served-by-the-copy = {
      expr = [
        (read u [ 6 ])
        (read u [ "s" ])
        (called u [ 6 ])
      ];
      expected = [
        6
        "s"
        6
      ];
    };
    # with no member left that takes 5, the union refuses
    test-a-value-no-member-takes-is-refused = {
      expr = read (gt.either copy gt.str) [ 5 ];
      expected = "REFUSED";
    };
  };
}
