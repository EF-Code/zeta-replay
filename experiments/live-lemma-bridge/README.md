# Live retrieval for the bounded Lean bridge

This is a frozen-weight follow-up on 24 newly authored Lean core goals in
four domains. References are checked for the same allowed kernel axioms
before ranking. Neither the proof, the reference name, nor the cohort's
family label is an input to the ranker. No model inference or training is
part of this symbolic benchmark.

Lean exports theorem names and elaborated constants from conclusion and
full type for seven core namespaces (Nat, List, Option, Fin, Array, Prod,
Sum). The query uses only its own elaborated statement. The fixed formula
gives rare matching operators extra weight, especially in the target.
There are no learned or per-goal weights.

All proof arms begin with the same fixed original-state closer and use the
same 150,000 Lean heartbeat ceiling and 15-second wall limit. Candidate
application uses the previous bounded bridge, with at most 29 attempts per
hint, followed by that closer. Primary comparison: top three vs no hint;
also compare to ranks 4–6 with the same width. The top-one and rank-four
arms check single-hint budget. The reference-one arm is a diagnostic:
a named useful theorem can occur anywhere in a reference proof, and one
bridge application of it need not suffice. Only accepted, axiom-audited
complete proofs count. Retrieval ranks are frozen before measuring proofs.

```sh
d=experiments/live-lemma-bridge
python "$d/run.py" --lean /path/to/lean freeze
python "$d/run.py" --lean /path/to/lean evaluate
```

This is a small core-library pilot, not a ProofNet or Mathlib improvement.
Some common results may already be easy for built-in Lean automation.

A post hoc width check retains the original rankings and extends them to
12. It compares ranks 1–6 to ranks 7–12, with the same heartbeat ceiling
and the same branch count at each width. This checks the effect of widening
on the already measured cohort, not generalization on a second holdout.

```sh
python "$d/run.py" --lean /path/to/lean --wider freeze
python "$d/run.py" --lean /path/to/lean --wider evaluate
```
