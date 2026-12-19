# Equality transport before instance synthesis

The [preregistration](manifest.json) locks six class goals (four propositions reconstructed from named Mathlib declarations, two explicitly labeled statement variants) and two natural non-class hard controls. They are new to ZetaReplay’s scored cohorts. Natural declarations were selected from a mechanism-enriched source slice, not randomly sampled or claimed as untouched library-wide transfer. The locked equality support is provided to both normalized arms, so this does **not** measure premise retrieval. For named instances whose declarations are imported, the exact target instance is disabled in all arms. Stock indirect library facts remain available. Source anchors and file digests are checked against the pinned Mathlib commit.

Each arm gets one fresh process, 250,000 heartbeats and 50 wall seconds. Bare synthesis isolates the absence of a rewrite. Both normalized arms get the same exact rewrite (direction and location); the control tries assumption, reflexivity, simplification and local proof search, while the treatment adds `infer_instance`. Process order rotates from a case digest. Source elaboration is separate. Independent proof reproduction and allowed-axiom verification are required; resource limits and discrepancies never count as proofs. No candidate proof body is loaded by the runner.

With Lean 4.34.0 and the exact Mathlib commit from the manifest checked out separately:

```sh
modules=$(python -c 'import json; print(*sorted({r["module"] for r in json.load(open("experiments/textbook-transport/manifest.json"))["rows"]}))')
(cd "$MATHLIB" && lake exe cache get $modules)
export LEAN_PATH="$(cd "$MATHLIB" && lake env printenv LEAN_PATH)"
python -m discovery.textbook_transport --lean "$LEAN" --mathlib "$MATHLIB" \
  --manifest experiments/textbook-transport/manifest.json --out /tmp/textbook-transport.json
```

Compare class and non-class partitions separately. The former ZetaReplay cases and custom Boolean mechanism control are not counted here.

## Supplied-rewrite result

[Immutable receipt](results.json): 8/8 statements elaborated. On four natural class statements, bare synthesis and the same-rewrite native control each proved 0/4; the treatment proved 4/4. On two derived class statements, both normalized arms proved the same one; bare synthesis proved neither. On the two natural non-class hard controls, all arms proved 0/2. Each accepted proof was reproduced with the same allowed axioms. The result isolates a useful finishing operation; it does not measure automatic rewrite discovery or general theorem proving.

## Automatic selector control

[`ZrTransportAuto.lean`](../../lean/ZrTransportAuto.lean) adds a bounded per-goal search over at most eight local rewrite directions and sixteen directions from Lean’s discrimination tree for the imported environment. It tests one rewrite per branch and only discharges rewrite side conditions by assumption. It refuses non-class goals; the wrapper first tries `simp_all` and `grind`. The executable controls verify a local equality, an indexed equality from an imported module, a class with no available proof, and the non-class gate. Twice independently checked, all accepted controls have no axioms. Copy the three Lean files to one directory and run `LEAN_PATH=. lean -o ZrTransportAuto.olean ZrTransportAuto.lean`, `LEAN_PATH=. lean -o ZrTransportFixtures.olean ZrTransportFixtures.lean`, and `LEAN_PATH=. lean ZrTransportControl.lean` twice with Lean 4.34.0. The selected equalities are `h` and `discloseIndex` in these controls. They are fixtures, not an automatic external score.
