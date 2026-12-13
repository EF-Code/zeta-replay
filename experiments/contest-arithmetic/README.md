# Contest arithmetic benchmark and modular proof synthesis

ZetaReplay automatically proved two exact published miniF2F statements
left open by the stronger Lean core baseline. In both cases it searched
for a modulus, found one that rules out the equality for every residue
tuple, and generated a kernel-checked proof over **all integers**:

| miniF2F statement | Automatically selected modulus |
|---|---:|
| `4*x^3 - 7*y^3 ≠ 2003` | 7 |
| `x^5 ≠ y^2 + 4` | 11 |

The search enumerates residues only to propose a modulus. Lean checks
the residue obstruction with `decide +kernel` and checks a proof that
reduction modulo the candidate preserves each polynomial operation.
Incorrect moduli with recorded collisions fail certification. The
procedure also rejects a false control; the existence of a proposed
modulus alone never earns a proof.

## Scope and baseline

The experiment uses the [Lean 4 miniF2F fork at f0a20e1](https://github.com/google-deepmind/miniF2F/blob/f0a20e14c1eeccd859d51bb4c2b3ee487889c303/MiniF2F/Test.lean).
This is a core-compatible arithmetic subset, **not** the official full
miniF2F score. The original environment imports Mathlib; this run
uses Lean 4.36.0 with core Nat and Int notation aliases. The harness
leaves theorem statements intact, strips source proof bodies, and
screens each statement for elaboration. An elaboration-only axiom
exists in a disposable process and is never in the proof environment.
The published benchmark statements are not themselves reference proofs.

Of 72 source candidates, 53 elaborated and 29 passed the stronger
baseline (simplification, arithmetic, general reasoning, kernel
decision, and library search). There were 24 residuals across number
theory (6), algebra/order (10), and functional equations (8). The
modular procedure supports a narrow class of integer polynomial
inequalities, applicable to exactly two residuals. This is proof-search
engineering, not evidence of general mathematical reasoning, new
theorem discovery, or an improvement to trained weights.

The unchanged direct, decomposed and retrieved policies each proved
**0/24** residual goals under their original three-check cap. The
specialized modular pass proved **2/24 overall**, both supported
goals. This additional pass uses cheap finite enumeration followed by
one kernel check per proposed certificate; it is not an equal-compute
general prover comparison. The other 22 are out of this tactic's scope.

[Baseline and staged policy scores](summary.json) · [Residual list](residual.json) · [Modulus traces and rejected controls](modular.json) ·
[Lean proof sources](modular-certificates.json)

```sh
git clone https://github.com/google-deepmind/miniF2F.git /tmp/miniF2F
git -C /tmp/miniF2F checkout f0a20e14c1eeccd859d51bb4c2b3ee487889c303
python -m discovery.contest_gate --lean lean --source /tmp/miniF2F/MiniF2F/Test.lean --out /tmp/contest
python -m discovery.contest_modular --lean lean --run /tmp/contest --out /tmp/modular
```
