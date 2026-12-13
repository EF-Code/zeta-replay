# Premise selection on four Lean goal families

**Decision: keep simple lexical retrieval as the baseline.** Ranking lemma
conclusions separately did not improve proof rate or reduce attempts on
this pilot. This is an evaluation of premise ranking, not evidence that
retrieval beats Lean's existing automation.

| Policy | First attempt | Within three attempts | Attempts used |
|---|---:|---:|---:|
| Fixed hash order | 2/12 | 2/12 | 32 |
| Whole-statement token overlap | 6/12 | 9/12 | 22 |
| Conclusion-first token overlap | 6/12 | 9/12 | 22 |
| Lean built-ins, no pilot catalog (separate control) | — | 12/12 | See log |

Both retrieval policies solved the same goals: 2/3 order inequalities,
3/3 list identities, 3/3 option operations, and 1/3 Boolean identities.
Their three failures distinguish two separate bottlenecks:

- **Ranking:** the applicable declarations for two Boolean goals fell
  outside both top-three lists. Given those declarations, the original
  apply tactic succeeds without modification.
- **Application:** both shortlists already had the needed arithmetic
  premise. Applying it directly did not match `1 + x` to `x + 1`. An
  explicit commutativity rewrite closes it. These checks are post-hoc
  diagnostics, not extra successes in either arm.

The 12 goals and 24 premises were authored together. The exact inputs and
policy were frozen for this run, but the suite is neither blind nor
representative of difficult proofs. The three built-in tactics solving
every goal put a clear ceiling on what this fixture can demonstrate.
No model or weights were changed.

[Run log](run.json) · [Lean certificates](Certificates.lean) ·
[Failure diagnosis](Diagnosis.lean) · [Built-in automation](builtin-check.json)

```sh
python -m discovery.premise_pilot --lean lean --out /tmp/premise-pilot
python -m discovery.premise_sanity --lean lean --out /tmp/premise-builtins
lean /tmp/premise-pilot/Certificates.lean
lean experiments/premise-selection/Diagnosis.lean
```
