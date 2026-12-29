# `enum`s DECLARED THROUGH A DOOR ARE UNITED IN GEN'S ENGINE AS NIXPKGS UNITES THEM. nixpkgs' `enum` joins to the union of
# both value lists, so an option declared `enum [ "a" "b" ]` and `enum [ "c" ]` holds "a", "b" and "c". A door
# (`defineType`, `mkOptionType`) closes the record it returns under `typeMerge`, and laid the first declaration's whole
# check on that union: at `defineType` in gen's engine the first declaration's check then refused what only the second
# declares, and the reverse. The fold owes each declaration's check on that declaration's own values, and now takes the
# union without the closure (`interface.rebuildClosed`, `importedMerge`).
# Every served value is read beside nixpkgs' twin: the same declarations without a door, in nixpkgs' `lib.evalModules`.
# Red where the widening arm is absent: every cell but the two that are refusals throughout. Red where the join admits any
# value: `a-value-in-neither`. Red where a pair with no join answers an operand: `an-enum-beside-another-type`. Red where
# the union owes no declaration its check: the refused halves of `an-authors-check` and `a-met-record`.
# The door's answer says how to lift it off its closure, and gen's fold, which owes each check beside the join, does.
# Nothing is said to a relation, so an author's own `typeMerge` is handed nixpkgs' functor. Red where the fold writes a
# field on that functor: `an-authors-relation-reads-nixpkgs-functor` (refused) and `an-authors-closed-relation` (an abort
# `tryEval` does not catch). Red where an answer an author edited is lifted: `an-authors-edit-of-a-doors-answer`.
{ genMerge, nixpkgsLib, ... }:
let
  gm = genMerge;
  nl = nixpkgsLib;
  np = nl.types;
  inherit (builtins) concatMap listToAttrs mapAttrs;
  doors = {
    define = gm.types.defineType;
    mk = gm.mkOptionType;
  };
  read =
    config:
    let
      r = builtins.tryEval (builtins.deepSeq config.x config.x);
    in
    if r.success then r.value else "REFUSED";
  # `defs` are the definitions, one module each, so an override meets the others as it does across files
  modules =
    ts: defs:
    map (type: { options.x = nl.mkOption { inherit type; }; }) ts ++ map (x: { inherit x; }) defs;
  gen = ts: defs: read (gm.evalModuleTree { } (modules ts defs)).config;
  twin = ts: defs: read (nl.evalModules { modules = modules ts defs; }).config;
  # the reading at each door, over declarations written as nixpkgs' own types
  atDoors = ts: defs: mapAttrs (_: door: gen (map door ts) defs) doors;
  both = v: mapAttrs (_: _: v) doors;
  ab = np.enum [
    "a"
    "b"
  ];
  c = np.enum [ "c" ];
  de = np.enum [
    "d"
    "e"
  ];
  orders2 = p: q: {
    first = [
      p
      q
    ];
    second = [
      q
      p
    ];
  };
  # every order of the three declarations
  orders3 = listToAttrs (
    concatMap
      (o: [
        {
          name = builtins.concatStringsSep "-" o;
          value = map (n: { inherit ab c de; }.${n}) o;
        }
      ])
      [
        [
          "ab"
          "c"
          "de"
        ]
        [
          "ab"
          "de"
          "c"
        ]
        [
          "c"
          "ab"
          "de"
        ]
        [
          "c"
          "de"
          "ab"
        ]
        [
          "de"
          "ab"
          "c"
        ]
        [
          "de"
          "c"
          "ab"
        ]
      ]
  );
  perValue =
    f: vs:
    listToAttrs (
      map (v: {
        name = v;
        value = f v;
      }) vs
    );
  members = [
    "a"
    "b"
    "c"
    "d"
    "e"
  ];
  # an `enum` whose author states the relation, declared after `enum [ "a" ]`, whose value is read: undoored and through
  # `defineType` in gen's engine, and undoored in nixpkgs'
  underRelation =
    typeMerge:
    let
      ts = [
        (np.enum [ "a" ])
        (np.enum [ "b" ] // { inherit typeMerge; })
      ];
    in
    {
      undoored = gen ts [ "a" ];
      define = gen (map doors.define ts) [ "a" ];
      nixpkgs = twin ts [ "a" ];
    };
  asNixpkgs = {
    undoored = "a";
    define = "a";
    nixpkgs = "a";
  };
  # a check an author lays on the first enum's own values
  notB = np.addCheck ab (v: v != "b");
in
{
  flake.tests.enum-door-join = {
    test-two-enums-hold-each-others-values-in-either-order = {
      expr = mapAttrs (_: ts: {
        gen = perValue (v: atDoors ts [ v ]) [
          "a"
          "b"
          "c"
        ];
        nixpkgs = perValue (v: twin ts [ v ]) [
          "a"
          "b"
          "c"
        ];
      }) (orders2 ab c);
      expected = mapAttrs (_: _: {
        gen = perValue both [
          "a"
          "b"
          "c"
        ];
        nixpkgs = perValue (v: v) [
          "a"
          "b"
          "c"
        ];
      }) (orders2 ab c);
    };
    test-a-value-in-neither-enum-is-refused = {
      expr = mapAttrs (_: ts: {
        gen = atDoors ts [ "z" ];
        nixpkgs = twin ts [ "z" ];
      }) (orders2 ab c);
      expected = mapAttrs (_: _: {
        gen = both "REFUSED";
        nixpkgs = "REFUSED";
      }) (orders2 ab c);
    };
    test-three-enums-hold-every-value-in-every-order = {
      expr = mapAttrs (_: ts: {
        gen = perValue (v: atDoors ts [ v ]) (members ++ [ "z" ]);
        nixpkgs = perValue (v: twin ts [ v ]) (members ++ [ "z" ]);
      }) orders3;
      expected = mapAttrs (_: _: {
        gen = perValue both members // {
          z = both "REFUSED";
        };
        nixpkgs = perValue (v: v) members // {
          z = "REFUSED";
        };
      }) orders3;
    };
    # no union exists of an `enum` and a type of another name: refused in either order, as nixpkgs refuses the pair
    test-an-enum-beside-another-type-is-refused =
      let
        beside = {
          str = np.str;
          int = np.int;
          nullOr = np.nullOr c;
          listOf = np.listOf c;
        };
        arm = f: mapAttrs (_: o: mapAttrs (_: f) (orders2 ab o)) beside;
      in
      {
        expr = {
          gen = arm (ts: atDoors ts [ "a" ]);
          nixpkgs = arm (ts: twin ts [ "a" ]);
        };
        expected = {
          gen = arm (_: both "REFUSED");
          nixpkgs = arm (_: "REFUSED");
        };
      };
    test-the-union-is-read-after-override-priorities =
      let
        cases = {
          force-over-other = [
            (nl.mkForce "a")
            "c"
          ];
          other-under-force = [
            "a"
            (nl.mkForce "c")
          ];
          default-under-other = [
            (nl.mkDefault "a")
            "c"
          ];
          default-alone = [ (nl.mkDefault "a") ];
          force-a-value-in-neither = [
            (nl.mkForce "z")
            "a"
          ];
          a-value-in-neither-overridden = [
            (nl.mkDefault "z")
            "a"
          ];
        };
        served = {
          force-over-other = "a";
          other-under-force = "c";
          default-under-other = "c";
          default-alone = "a";
          force-a-value-in-neither = "REFUSED";
          a-value-in-neither-overridden = "a";
        };
      in
      {
        expr = mapAttrs (_: ts: {
          gen = mapAttrs (_: atDoors ts) cases;
          nixpkgs = mapAttrs (_: twin ts) cases;
        }) (orders2 ab c);
        expected = mapAttrs (_: _: {
          gen = mapAttrs (_: both) served;
          nixpkgs = served;
        }) (orders2 ab c);
      };
    # a gen container joins its elements in gen's relation, whichever engine evaluates the option, so the union is read one
    # level down in both engines
    test-door-enums-below-a-gen-container-are-united-in-both-engines =
      let
        shapes = {
          listOf = {
            own = gm.types.listOf;
            theirs = np.listOf;
            value = v: [ v ];
          };
          attrsOf = {
            own = gm.types.attrsOf;
            theirs = np.attrsOf;
            value = v: { k = v; };
          };
          nullOr = {
            own = gm.types.nullOr;
            theirs = np.nullOr;
            value = v: v;
          };
        };
        arm = f: mapAttrs (_: s: mapAttrs (_: f s) (orders2 ab c)) shapes;
        values = [
          "a"
          "c"
          "z"
        ];
      in
      {
        expr = {
          gen = arm (s: ts: perValue (v: gen (map (t: s.own (doors.define t)) ts) [ (s.value v) ]) values);
          foreign = arm (
            s: ts: perValue (v: twin (map (t: s.own (doors.define t)) ts) [ (s.value v) ]) values
          );
          nixpkgs = arm (s: ts: perValue (v: twin (map s.theirs ts) [ (s.value v) ]) values);
        };
        expected =
          let
            want = arm (
              s: _: {
                a = s.value "a";
                c = s.value "c";
                z = "REFUSED";
              }
            );
          in
          {
            gen = want;
            foreign = want;
            nixpkgs = want;
          };
      };
    # an `enum` declared twice, or beside a copy of it an author checks, joins to a met record; one more declaration is
    # united with that record's join as with a first declaration
    test-a-met-record-over-door-enums-is-united-with-one-more =
      let
        list = map gm.types.listOf;
        ab' = doors.define ab;
        c' = doors.define c;
        checked = doors.mk notB;
      in
      {
        expr = {
          gen = {
            repeated-first = gen (list [
              ab'
              ab'
              c'
            ]) [ [ "c" ] ];
            repeated-last = gen (list [
              c'
              ab'
              ab'
            ]) [ [ "c" ] ];
            checked = gen (list [
              c'
              checked
              ab'
            ]) [ [ "c" ] ];
            checked-rejects = gen (list [
              c'
              checked
              ab'
            ]) [ [ "b" ] ];
          };
          nixpkgs = twin (map np.listOf [
            c
            ab
            ab
          ]) [ [ "c" ] ];
        };
        expected = {
          gen = {
            repeated-first = [ "c" ];
            repeated-last = [ "c" ];
            checked = [ "c" ];
            checked-rejects = "REFUSED";
          };
          nixpkgs = [ "c" ];
        };
      };
    # the author's check is owed on its own declaration's values, beside an enum that holds the rejected value too; the
    # values only the partner declares are served. nixpkgs rebuilds the union without the check and serves "b": a check it
    # drops, which gen's engine keeps, so the twin is read for the served values only
    test-an-authors-check-still-refuses-what-its-own-enum-holds =
      let
        bc = np.enum [
          "b"
          "c"
        ];
        arm = f: {
          disjoint = mapAttrs (_: f) (orders2 notB c);
          overlapping = mapAttrs (_: f) (orders2 notB bc);
        };
      in
      {
        expr = {
          gen = arm (
            ts:
            perValue (v: atDoors ts [ v ]) [
              "a"
              "b"
              "c"
            ]
          );
          nixpkgs = arm (
            ts:
            perValue (v: twin ts [ v ]) [
              "a"
              "c"
            ]
          );
        };
        expected = {
          gen = arm (_: {
            a = both "a";
            b = both "REFUSED";
            c = both "c";
          });
          nixpkgs = arm (_: {
            a = "a";
            c = "c";
          });
        };
      };
    test-an-authors-relation-reads-nixpkgs-functor = {
      expr = underRelation (
        f:
        if
          builtins.attrNames f == [
            "binOp"
            "name"
            "payload"
            "type"
          ]
        then
          ab
        else
          null
      );
      expected = asNixpkgs;
    };
    # a closed argument set aborts on a field it does not name: stated as the relation itself, behind a function that
    # shows no argument set, and as a functor
    test-an-authors-closed-relation-is-served =
      let
        closed =
          {
            name,
            type,
            payload,
            binOp,
          }:
          ab;
      in
      {
        expr = mapAttrs (_: underRelation) {
          inherit closed;
          wrapped = f: closed f;
          functor.__functor = _: closed;
        };
        expected = {
          closed = asNixpkgs;
          wrapped = asNixpkgs;
          functor = asNixpkgs;
        };
      };
    # an author's relation over the door's own: an answer passed on is united, and one the author edits is held to the
    # edit, whose check here admits "b" alone
    test-an-authors-edit-of-a-doors-answer-is-kept =
      let
        door = doors.define (np.enum [ "a" ]);
        over =
          edit:
          gen
            [
              (np.enum [ "b" ])
              (door // { typeMerge = f: door.typeMerge f // edit; })
            ]
            [ "a" ];
      in
      {
        expr = {
          passed-on = over { };
          edited = over { check = v: v == "b"; };
        };
        expected = {
          passed-on = "a";
          edited = "REFUSED";
        };
      };
  };
}
