# A UNION'S CHECKED MEMBERSHIP, the error-plane half of `tests/member-read.nix`. `either` and `nullOr` read a member
# that is no type (gen-algebra's `either`, a combinator record sharing this library's name; a scalar; a function) and
# refuse it by name, catchably, at `check`, with the text the fold throws for the same member. A fold that reaches the
# defect names the option, also when a foreign rewrite (nixpkgs' `addCheck`, a `//` copy) wraps the union: it reads
# checked membership as a value and defers the refusal to its own fold. A union is recognised by its role and its fold
# (`carries.alternatives` beside `mergeDefs.headJudge`; `nullOr`'s fold container tag beside `carries.element`), so a
# hand `//` record dropping its `carries` is read by membership. The value cells (catchability, path-locality, the
# controls) are in `tests/member-read.nix`.
{
  genMerge,
  genAlgebra,
  evalRequest,
  nixpkgsLib,
  ...
}:
let
  gm = genMerge;
  t = gm.types;
  np = nixpkgsLib.types;
  # a combinator record, not a type
  ae = genAlgebra.either;
  u = t.either ae t.str;
  read =
    type: v:
    builtins.deepSeq
      (evalRequest {
        modules = [
          { options.p = gm.mkOption { inherit type; }; }
          { p = v; }
        ];
      }).config
      null;
  readN =
    type: vs:
    builtins.deepSeq
      (evalRequest {
        modules = [ { options.p = gm.mkOption { inherit type; }; } ] ++ map (v: { p = v; }) vs;
      }).config
      null;
  thrown = msg: {
    type = "ThrownError";
    inherit msg;
  };
  neither = "answers neither this library's type vocabulary nor any field of the foreign protocol";
  notAType = kind: "is a value of type `${kind}', not a type";
  # `check` knows no option
  atCheck =
    reason: thrown "^gen-merge: a definition is folded through an element type that ${reason}$";
  # the fold names the option
  atFold =
    loc: reason: thrown "^gen-merge: option `${loc}' is folded through an element type that ${reason}$";
  adHoc = thrown "^gen-merge: the option `p' has a type `[^']*' that uses an ad-hoc `type // \\{ check = \\.\\.\\.; \\}' override, which the v2 merge protocol refuses; state the check with `addCheck' instead$";
  notOfType =
    desc:
    thrown "^gen-merge: a definition for option `p' is not of type `${desc}'[.] Definition values:\n- In `<unknown-file>':[^`]*$";
in
{
  flake.testsError.member-read = {
    # ── `check` refuses a member that is no type, either operand, and `nullOr`'s
    test-either-of-a-non-type-and-a-type-refuses-at-check = {
      expr = (t.either ae t.str).check 1;
      expectedError = atCheck neither;
    };
    test-either-of-a-type-and-a-non-type-refuses-at-check = {
      expr = (t.either t.str ae).check 1;
      expectedError = atCheck neither;
    };
    test-nullOr-of-a-non-type-refuses-at-check = {
      expr = (t.nullOr ae).check 1;
      expectedError = atCheck neither;
    };
    test-nullOr-of-a-function-refuses-at-check = {
      expr = (t.nullOr (x: x)).check 1;
      expectedError = atCheck "is a function, not a type \\(a type constructor must be applied\\)";
    };
    # a value the first member is asked about first still reaches the defect in the second
    test-either-of-a-non-type-first-refuses-a-string = {
      expr = (t.either ae t.str).check "s";
      expectedError = atCheck neither;
    };
    # ── nested unions: the check refuses through each nesting
    test-check-either-either-nontype-refuses = {
      expr = (t.either (t.either ae t.str) t.int).check 1;
      expectedError = atCheck neither;
    };
    test-check-either-nullOr-nontype-refuses = {
      expr = (t.either (t.nullOr ae) t.int).check "a";
      expectedError = atCheck neither;
    };
    test-check-nullOr-either-nontype-refuses = {
      expr = (t.nullOr (t.either ae t.str)).check 1;
      expectedError = atCheck neither;
    };
    test-check-either-either-scalar-refuses = {
      expr = (t.either (t.either 5 t.str) t.int).check "a";
      expectedError = atCheck (notAType "int");
    };
    test-check-nullOr-nullOr-nontype-refuses = {
      expr = (t.nullOr (t.nullOr ae)).check 1;
      expectedError = atCheck neither;
    };
    # ── a check read through a rewrite or a copy still refuses
    test-check-through-np-addCheck-refuses = {
      expr = (np.addCheck u (_: true)).check 1;
      expectedError = atCheck neither;
    };
    test-check-of-a-union-over-np-addCheck-refuses = {
      expr = (t.either (np.addCheck u (_: true)) t.int).check 1;
      expectedError = atCheck neither;
    };
    test-check-of-a-check-copy-refuses = {
      expr = (u // { check = v: u.check v; }).check 1;
      expectedError = atCheck neither;
    };
    test-check-of-an-admits-copy-refuses = {
      expr = (u // { admits = v: u.admits v; }).check 1;
      expectedError = atCheck neither;
    };
  };

  # The fold names the option: a direct union, nested unions at one to four definitions, and containers.
  flake.testsError.member-read-fold = {
    test-either-of-a-non-type-folded-at-an-option-names-it = {
      expr = read u 1;
      expectedError = atFold "p" neither;
    };
    test-fold-either-either-scalar-names-option = {
      expr = read (t.either (t.either 5 t.str) t.int) "a";
      expectedError = atFold "p" (notAType "int");
    };
    test-fold-either-nullOr-scalar-names-option = {
      expr = read (t.either (t.nullOr 5) t.int) "a";
      expectedError = atFold "p" (notAType "int");
    };
    test-fold-either-either-nontype-names-option = {
      expr = read (t.either (t.either ae t.str) t.int) 1;
      expectedError = atFold "p" neither;
    };
    test-fold-nullOr-nullOr-nontype-names-option = {
      expr = read (t.nullOr (t.nullOr ae)) 1;
      expectedError = atFold "p" neither;
    };
    test-fold-nested-two-definitions-str-int = {
      expr = readN (t.either (t.either 5 t.str) t.int) [
        "a"
        1
      ];
      expectedError = atFold "p" (notAType "int");
    };
    test-fold-nested-two-definitions-int-str = {
      expr = readN (t.either (t.either 5 t.str) t.int) [
        1
        "a"
      ];
      expectedError = atFold "p" (notAType "int");
    };
    test-fold-nested-three-definitions = {
      expr = readN (t.either (t.either 5 t.str) t.int) [
        "a"
        "a"
        "a"
      ];
      expectedError = atFold "p" (notAType "int");
    };
    test-fold-nested-four-definitions = {
      expr = readN (t.either (t.nullOr 5) t.int) [
        "a"
        "b"
        "c"
        "d"
      ];
      expectedError = atFold "p" (notAType "int");
    };
    test-fold-attrsOf-nested-names-the-entry = {
      expr = read (t.attrsOf (t.either (t.either 5 t.str) t.int)) { a = "a"; };
      expectedError = atFold "p\\.a" (notAType "int");
    };
    test-fold-listOf-nested-names-the-entry = {
      expr = read (t.listOf (t.either (t.either ae t.str) t.int)) [ 1 ];
      expectedError = atFold "p\\.\"\\[definition 1-entry 1\\]\"" neither;
    };
  };

  # A foreign rewrite over the union: the fold defers the defect to itself and names the option, and a rewrite's own
  # predicate still refuses where no defect is on the path.
  flake.testsError.member-read-rewrite = {
    test-fold-through-np-addCheck-names-option = {
      expr = read (np.addCheck u (_: true)) 1;
      expectedError = atFold "p" neither;
    };
    test-fold-of-a-union-over-np-addCheck-names-option = {
      expr = read (t.either (np.addCheck u (_: true)) t.int) 1;
      expectedError = atFold "p" neither;
    };
    test-fold-of-a-union-over-np-addCheck-scalar-names-option = {
      expr = read (t.either (np.addCheck (t.either 5 t.str) (_: true)) t.int) "a";
      expectedError = atFold "p" (notAType "int");
    };
    # a `// { check }` copy is refused as an ad-hoc override, nested and direct
    test-fold-of-a-union-over-a-check-copy-is-ad-hoc = {
      expr = read (t.either (u // { check = v: u.check v; }) t.int) 1;
      expectedError = adHoc;
    };
    test-fold-of-a-check-copy-is-ad-hoc = {
      expr = read (u // { check = v: u.check v; }) 1;
      expectedError = adHoc;
    };
    test-fold-refinement-applied-off-defect = {
      expr = read (np.addCheck (t.either t.str ae) (_: false)) "s";
      expectedError = notOfType "string or raw value";
    };
    test-fold-refinement-typed-control = {
      expr = read (np.addCheck (t.either t.str t.int) (v: v != 1)) 1;
      expectedError = notOfType "string or signed integer";
    };
    test-fold-of-an-admits-copy-names-option = {
      expr = read (u // { admits = v: u.admits v; }) 1;
      expectedError = atFold "p" neither;
    };
    # stated, not owned: a member's own throw propagates
    test-a-throwing-member-propagates = {
      expr =
        (t.either (t.either {
          _type = "option-type";
          name = "boom";
          description = "boom";
          check = _: throw "member-boom";
          merge = loc: defs: (builtins.head defs).value;
        } t.str) t.int).check
          "s";
      expectedError = thrown "^member-boom$";
    };
  };

  # Stated, not owned: a hand `//` record keeping a union's fold and dropping its role. `carries` states by role what a
  # type carries (`nullOr`'s and `postFold`'s `recarry` law), so a record stating none is not a union to a role reader:
  # its own published check still refuses (the export closes over the constructed record), its fold still names the
  # option, and a nested read takes it by membership. The nested reads and the typed control are value cells.
  flake.testsError.member-read-roleless-copy =
    let
      uc = u // {
        carries = { };
      };
      nc = t.nullOr ae // {
        carries = { };
      };
    in
    {
      test-check-either-carries-dropped = {
        expr = uc.check 1;
        expectedError = atCheck neither;
      };
      test-check-nullOr-carries-dropped = {
        expr = nc.check 1;
        expectedError = atCheck neither;
      };
      test-fold-either-carries-dropped = {
        expr = read uc 1;
        expectedError = atFold "p" neither;
      };
      test-fold-nullOr-carries-dropped = {
        expr = read nc 1;
        expectedError = atFold "p" neither;
      };
      test-fold-nested-either-carries-dropped = {
        expr = read (t.either uc t.int) 1;
        expectedError = atFold "p" neither;
      };
      # the rewrite reads the copy's published check, which refuses; the option name is not kept here
      test-rewrite-either-carries-dropped = {
        expr = read (np.addCheck uc (_: true)) 1;
        expectedError = atCheck neither;
      };
    };

  # A derived union (`deriveType`) is recognised as its base is: its check refuses, nested too, and its fold names the
  # option.
  flake.testsError.member-read-derived =
    let
      du = gm.deriveType { } "tagged" u;
      dn = gm.deriveType { } "tagged" (t.nullOr ae);
    in
    {
      test-check-derived-either = {
        expr = du.check 1;
        expectedError = atCheck neither;
      };
      test-check-derived-nullOr = {
        expr = dn.check 1;
        expectedError = atCheck neither;
      };
      test-fold-derived-either = {
        expr = read du 1;
        expectedError = atFold "p" neither;
      };
      test-check-nested-derived = {
        expr = (t.either du t.int).check 1;
        expectedError = atCheck neither;
      };
    };
}
