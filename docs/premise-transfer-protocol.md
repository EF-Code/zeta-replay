# Premise selection transfer pilot

The digit-set experiment showed that a hand-selected reduction works.
This pilot asks whether the system can rank useful premises without
being told which lemma to use. It covers Nat inequalities, List
identities, Option operations and Boolean identities. Those differ from
digit truncation, but the targets and catalog were prepared together:
this is a frozen development suite, not a blind statistical holdout.

All policies rank the same 24 separately Lean-checked premises. The
baseline uses Jaccard overlap on the whole statement. The alternative
first compares the conclusion tokens, then compares whole statements
as a tie-breaker. A fixed hash order is a second control. Every arm
uses the same tactic (introduce assumptions, apply one premise, close
remaining subgoals with local assumptions), three logical attempts,
and the same proof gate. Report at-one and at-three results; do not
tune the rule on these outcomes and call the same set a holdout.
The harness records hashes of the inputs. No weights are changed.

## Next evaluation gate

Select goals from independently authored proof families, with exact
statements and library revision frozen before running the selectors.
Exclude each target declaration from its own candidate environment and
remove direct restatements. Keep proofs for adjudication, not retrieval
or ranking. Run ordinary Lean automation as a first-class baseline and
report total scores alongside the subset it does not already solve.
Run equal-budget lexical and candidate selectors on the same goals and
catalog. For each failure, distinguish whether a useful premise was
retrieved from whether the prover could use it. Only replace lexical
ranking if the new approach wins on the independently selected suite.
