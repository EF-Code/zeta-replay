# Retaining Lean proof states under a fixed budget

## Protocol

We fixed 24 ProofNet-Verified statements before tactic scoring, four
per textbook, with no repeated IDs from the previous study cohorts. We
used a salted ordering of standalone statements and replaced ineligible
nominees only after checking elaboration and whether a nominated Mathlib
declaration was available. Neither screening step ran a solver. Some
questions remain mathematically related to earlier exercises; disjoint IDs
are not a claim of disjoint proof families. All arms received the same
one manually selected declaration per goal.

Each arm had 250,000 Lean heartbeats and 50 seconds. Fallback allocated
half to directed application and half to forward application. Aesop used
the candidate as a local forward and apply rule, falling back to a local
apply rule if needed, within one Lean cap. State search retained whole
Lean states and tried a fixed menu of primitive moves. All subgoals in
one node shared the original Lean metavariable context. The frontier
was bounded to 64 nodes, depth five, and 16 expansions. The winner's
certificate was checked for admissions and unexpected axioms. No model
inference or weight updates ran.

## Fixed-hint results

| Arm | Kernel-accepted proofs |
|---|---:|
| Existing shared-budget fallback | 4/24 |
| Aesop with the same hint | 3/24 |
| Bounded retained-state search | 6/24 |

State search kept all four fallback successes. It added ProofNet 3
(finding an element of order two) and ProofNet 16 (representing an
intersection as a submodule). Their accepted paths were depth two and
three and included applications of the nominated premise. Two of the six
solutions came from a generic closer without a hint step; the other four
used the nominated declaration on the winning path. In 11 of 18
unsolved cases there was no accepted state-changing hint step; in the
other seven, the hint produced at least one successor with remaining
obligations. This telemetry locates where this tactic stopped, not the
logical necessity or sufficiency of the chosen hint.

The comparison borrows the idea of preserving connected subgoal states
from [HyperTree Proof Search](https://arxiv.org/abs/2205.11491).
It does not implement HTPS training, Monte Carlo search or value learning.
Aesop is the off-the-shelf search control
([paper](https://doi.org/10.1145/3573105.3575671)).

## Reproduce

Use ProofNet-Verified, Mathlib and Lean 4.34.0 pinned in the
[original benchmark](../textbook-transfer/README.md) and its Lean search
path. The archived frozen manifest is the input to the scored run.

```sh
M=experiments/textbook-state-search/frozen.json
python -m discovery.textbook_state_search --lean "$LEAN" --proofnet "$PROOFNET" \
  --frozen "$M" --out /tmp/zeta-strategies.json

python -m discovery.textbook_premise_probe --lean "$LEAN" --proofnet "$PROOFNET" \
  --frozen "$M" --out /tmp/zeta-retrieval.json

python -m discovery.textbook_premise_probe --lean "$LEAN" --proofnet "$PROOFNET" \
  --frozen "$M" --control --out /tmp/zeta-irrelevant.json
```

## Premise source intervention

On the **same** 24 goals, we then replaced the chosen declaration with
either an irrelevant closed fact or the top theorem picked from the
imported environment by symbol overlap. The ranker inspected theorem
types, not bodies, and had no access to the chosen hints or official
proofs. Ranking time counted against the same overall Lean budget.

| State-search input | Accepted | Heartbeat-limited |
|---|---:|---:|
| Chosen hint | 6/24 | 0 |
| Top automatic premise | 4/24 | 8 |
| Irrelevant closed fact | 2/24 | 0 |

The automatic arm retained ProofNet 3 by independently retrieving its
Cauchy-theorem hint. It also solved ProofNet 225, which the manual arm
missed, by selecting `Subgroup.inf_eq_bot_of_coprime` instead of the
nominated subgroup-cardinality lemma. Both proofs used a retrieved
premise. The other two successes also occurred with the irrelevant fact.
The chosen hint was top-ranked on three goals and appeared in the top
five on four. This is overlap with a human nomination, not an estimate of
retrieval recall against reference proofs.

Separate cost probes on ProofNet 3, 16, and 201 counted approximately
68,646, 235,816, and 288,962 Lean heartbeat units just in ranking, using
the IO heartbeat counter divided by 1,000. These are diagnostic readings,
not extra benchmark trials. ProofNet 23 illustrates a second useful case:
the nominated lemma was ranked first, but the automatic arm exhausted
the budget while the supplied-hint arm succeeded. The ranker can find
useful lemmas, but it is too expensive and too imprecise to make it the
default. Precompute postings from declaration types rather than scanning
the environment for each query, then compare the same ranker at matched
budget before adding further search or training.
