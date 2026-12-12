# Cross-family counterexample reuse

Can witnesses found while testing one transformation help screen conjectures
about another? This CPU experiment takes four counterexamples from the
[frozen complement run](../complement-discovery) and puts them first in the
screen for path reversal and step duplication. Neither target family
contributed witnesses to that bank.

| Transformation | Cold checks | Reused-witness checks | Exhaustive matched-control range | Lean-verified / refuted |
|---|---:|---:|---:|---:|
| Reverse the path | 421 | 405 | 405–414 | 3 / 13 |
| Duplicate every step | 405 | 395 | 395–399 | 3 / 9 |
| Pooled | 826 | 800 | 800–812 | 6 / 22 |

The witness bank saved 26 candidate–word evaluations (3.1%). All savings
came from rejecting false candidates sooner: those candidates took 64
checks cold and 38 with reuse. Every surviving candidate still needed the
full screen and the same Lean proof search. No proof success depended on
the ordering.

### What the control measures

Each arm uses the same candidate set and all 127 binary words of lengths
zero through six. Cold search uses length-first lexicographic order. For
the control, exhaustively enumerate distinct four-word prefixes with the
same ordered length pattern as the witness bank (1, 1, 2, 2), then append
the unused words in the cold order. There are 24 such prefixes, including
the witness order. Use the same prefix in both families for the pooled
control. The memory order tied two of those 24 for the pooled minimum;
the median was 805.5 checks. This is a descriptive exact comparison, not
a significance test or an independent sample of domains.

The measured cost is a count of checks, not wall time, and treats the
source bank as already available. Its usefulness beyond short binary
paths is unknown. The experiment does not train or evaluate a neural
model, and the three transformation families share the same underlying
statistics.

### Certificates

Lean verified six universal identities. Reversing a path preserves step
counts and complements its area relative to the product of the counts.
Duplicating every step doubles both counts and multiplies the area by
four. The 22 concrete counterexamples were also checked independently
by Lean. These are rediscoveries of familiar facts, not claims of novelty.

- [Reversal certificates](reversePath.lean)
- [Step-duplication certificates](doubleSteps.lean)
- [Candidate, counterexample, and control data](run.json)

```sh
python -m discovery.transfer --lean lean --out cross-family-run
lean cross-family-run/reversePath.lean
lean cross-family-run/doubleSteps.lean
```

Requires Lean 4.36.0. A stronger experiment should freeze new domains
before training any ranker, test whether it improves verified discoveries
under an equal total budget, and charge it for training or retrieval
rather than counting only the final checks.
