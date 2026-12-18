# Non-diagonal quadratic transfer

This experiment asks whether the bounded search pattern from the diagonal pilot
can be adapted to integer forms with a genuine mixed term. It does not test
unaided model transfer or mathematical novelty. No model inference or training
was used.

## Frozen design

The manifest contains 12 targets each for ( (a,b,c) ) equal to (2,1,3),
(2,−3,5), (3,4,5), and (3,−5,7) in (ax²+bxy+cy²\ne n). Targets were selected
by sorting hashes of the integers 301–500, without filtering on representability.
The discriminants −23, −31, −44, −59 differ from −4, −8, −12, −24 in the
original diagonal cohort. Discriminant is preserved by unimodular integral
changes of variables, so the new forms are not just the original forms
expressed in a different integral basis.

Baseline: one standalone Lean `grind` attempt, exact witnesses in
`[-20,20]²`, and residue obstructions for moduli 2–31. The new stage runs
only on baseline residuals. It uses the classical completion-of-the-square
identity ([Rudnick, Binary Quadratic Forms](https://www.math.tau.ac.il/~rudnick/courses/analytic%20number%20theory%202022/Lecture_9%3Abinary_quadratic_forms.pdf))
in both variable orders to bound any potential witness, then emits a finite Lean
certificate. The comparison is incremental coverage, not a compute-matched
speed comparison.

| Stage | Lean proofs of non-representability | Lean refutations | Unresolved |
| --- | ---: | ---: | ---: |
| Baseline | 25 | 11 | 12 |
| With finite bounds | 37 | 11 | 0 |

An independent integer-root implementation agreed on all 48 verdicts. Lean
replayed all 48 declarations together. The box proof was rejected on the false
control (2x²+xy+3y²\ne13), witnessed by (2,1). This is transfer to a
closely related grammar after adding an explicit mathematical rule; the
original diagonal solver does not infer that rule. In particular, this is
not evidence that the frozen adapter learned a new proof technique.

## Reproduce

From the repository root, using Lean 4.36.0:

```sh
python -m discovery.mixed_quadratic --lean /path/to/lean --out experiments/mixed-quadratic
/path/to/lean experiments/mixed-quadratic/Certificates.lean
python -m unittest discover -s tests -p test_mixed_quadratic.py
```

## Exploratory wider-modulus control

On the 12 baseline residuals only, searching moduli 32–256 found obstructions
for 10. Lean certified nine under the same per-attempt checker; the modulus-169
script timed out. Two had no obstruction in the tested range. The finite-box
stage therefore added three accepted verdicts on top of what this exploratory
wider search actually certified. This does not rule out larger moduli or a
more efficient certificate. Timing-dependent timeouts can vary across hosts.

```sh
python -m discovery.mixed_quadratic_wide --lean /path/to/lean --out experiments/mixed-quadratic
/path/to/lean experiments/mixed-quadratic/WideModuli.lean
```
