# Erdős proof-search warm-up

This suite is inspired by the base-three and base-four digit sets in
[the pinned Formal Conjectures statement for Erdős #125](https://github.com/google-deepmind/formal-conjectures/blob/fcc65ae968f10a4a6309eeb2197d2f566f4d41c4/FormalConjectures/ErdosProblems/125.lean).
It uses a locally authored encoding of finite digit words in Lean
4.36.0, with no Mathlib dependency. It is **not** a solution or a
run of the full density problem. The [anchor manifest](../../discovery/erdos/anchors.json)
also pins the formal source and exact declaration of #728 for
later full-statement evaluation; neither original anchor was executed.

## Fixed bounded prover

The deterministic prover sees definitions and a single theorem
statement. It gets no reference or prior case certificates and
uses at most eight fixed tactic attempts, each in a fresh Lean
subprocess. Each attempt has a 150,000-heartbeat and 12-second
limit. Each accepted result is audited for axioms. A canary
confirms that a theorem admitted with `sorry` does not pass.

| Tier | Automatically proved |
|---|---:|
| Finite checks | 2/2 |
| Structural lemmas | 3/7 |
| Known false control | 0/1 accepted |

The prover used 55 attempts in this run. Its failures include
the upper bound on ternary words, stabilization of low members,
and the all-depth hole. This is the baseline result, not the
separate truth audit.

## Independent truth audit

The reference proof verifies all nine true statements and
refutes the false control. In this encoding **62 never occurs**
in the mixed sumset, at any pair of depths. The independent proof
does more than enumerate a finite table: it shows that entries
smaller than a cutoff power already appear at the cutoff depth.
That reduces a hypothetical representation of 62 at any depths
to the four-digit calculation. The baseline checked the
four-digit hole but did not find this reduction.

The [statement-only bundle](prompts.json) omits the reference and
the result labels. The [reference certificate](Reference.lean)
and [truth audit](truth-audit.json) are public for reproducibility
after the run. Because they are public, this exact suite is now
a development and regression benchmark, not a contamination-free
holdout for future models.

```sh
python -m discovery.erdos_bench --lean lean --out erdos-baseline
python -m discovery.erdos_reference --lean lean --out erdos-references
lean erdos-baseline/Baseline.lean
lean erdos-references/Reference.lean
```

See the [run log](run.json) for individual attempts. No model
weights changed and no language-model proof search was run.
