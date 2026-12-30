{ genMerge, nixpkgsLib, ... }:
let
  inherit (import ../tests/_fixtures/unique.nix { inherit genMerge nixpkgsLib; })
    g
    n
    t
    stock
    engines
    forms
    read
    at
    reject
    custom
    address
    foreign
    ;
  fails = expr: msg: {
    expr = builtins.deepSeq expr null;
    expectedError = {
      type = "ThrownError";
      inherit msg;
    };
  };
  phrase = "defined multiple times while it's expected to be unique[.]";
  message = text: ".*${phrase}\n${n.escapeRegex text}\nDefinition values:.*";
  named = message "Choose one weave.";
  lost = message "";
  typed = t.attrsOf t.int;
  bad = {
    bad = 1;
  };
  native = t.unique { message = "native"; } t.int;
  other = stock.unique { message = "stock"; } stock.int;
  cases =
    engine: ev: types:
    let
      wrap = custom types;
      sub = types.submodule { options.width = n.mkOption { type = types.int; }; };
      a = {
        width = 1;
      };
      b = {
        width = 2;
      };
      expected = if engine == "gen" then named else lost;
      two = type: defs: read ev [ type ] defs;
    in
    {
      test-sub = fails (two (wrap sub) [
        a
        b
      ]) expected;
      test-twice = fails (read ev [ (wrap sub) (wrap sub) ] [ a b ]) lost;
      test-attrs-sub = fails (two (wrap (types.attrsOf sub)) [
        { x = a; }
        { y = b; }
      ]) expected;
      test-sub-inside = fails (two (types.attrsOf (wrap sub)) [
        { x = a; }
        { x = b; }
      ]) expected;
      test-either-sub = fails (two (types.either (wrap sub) types.int) [
        a
        b
      ]) named;
      test-attrs = fails (two (wrap (types.attrsOf types.int)) [
        { x = 1; }
        { y = 2; }
      ]) named;
      test-invalid-first = fails (two (types.uniq types.int) [
        1
        "s"
      ]) ".*(not of type|cannot consume).*";
      test-bare = fails (two (types.uniq types.int) [
        (n.mkForce 1)
        (throw "bare definition")
      ]) ".*bare definition.*";
      test-equal = fails (two (types.uniq types.int) [
        1
        1
      ]) lost;
    };
  advice = ".*genMerge[.]types[.]uniq type or genMerge[.]types[.]unique.*Addresses require native nesting throughout.*";
in
{
  flake.testsError.unique =
    n.mapAttrs (
      engine: ev:
      n.mapAttrs (_: types: cases engine ev types) forms
      // {
        test-native-stock = fails (read ev [ native other ] [ 1 2 ]) (
          message (if engine == "gen" then "native" else "stock")
        );
        test-stock-native = fails (read ev [ other native ] [ 1 2 ]) (message "native");
        test-native-order = fails (read ev [ native (custom t t.int) ] [ 1 2 ]) named;
        test-native-reverse = fails (read ev [ (custom t t.int) native ] [ 1 2 ]) (message "native");
      }
    ) engines
    // {
      test-missing = fails (t.unique { }) ".*gen-merge[.]types[.]unique.*message.*";
      test-extra = fails (t.unique {
        message = "";
        extra = true;
      }) ".*gen-merge[.]types[.]unique.*extra.*";
      test-order =
        fails
          (at (custom t t.int) [
            (n.mkOrder 2000 1)
            (n.mkOrder 100 2)
          ])
          "The option `loom' is ${phrase}\nChoose one weave[.]\nDefinition values:\n- In `file-2': 2\n- In `file-1': 1\nUse .*mkForce.*mkDefault.*";
      test-shallow =
        fails
          (at (t.uniq (t.listOf t.int)) [
            [ (throw "not printed") ]
            [ 2 ]
          ])
          "The option `loom' is ${phrase}\n\nDefinition values:\n- In `file-2': <a list>\n- In `file-1': <a list>";
      test-functor = fails (at (native.functor.type native.functor.payload) [
        1
        1
      ]) (message "native");
      test-substitution = fails (at (native.substSubModules [ ]) [
        1
        1
      ]) lost;
      test-author-child = fails (at (t.uniq (reject typed)) [ bad ]) ".*bad weave.*";
      test-author-wrapper = fails (at (reject (t.uniq typed)) [ bad ]) ".*bad weave.*";
      test-author-both = fails (at (reject (t.uniq (reject typed))) [ bad ]) ".*bad weave.*";
      test-conflict-before-fallback = fails (at (t.either (t.uniq t.int) t.int) [
        1
        1
      ]) lost;
      test-open = fails (address foreign.direct) ".*graph: option .*loom.*foreign merge of `unique'.*${advice}";
      test-double = fails (address foreign.double) ".*declAt.*loom.*foreign merge of `unique'.*${advice}";
      test-inner = fails (address foreign.inner) ".*declAt.*loom.*foreign merge of `unique'.*${advice}";
      test-outer = fails (address foreign.outer) ".*declAt.*loom.*foreign merge of `coercedTo'.*so it has no declaration address$";
    };
}
