# One premise lookup after the first stalled residual state

Compare indexed top-one search against the same search with one additional
query. The experiment waits until a descendant reached through the original
premise is expanded and none of that node's ordinary rules closes the
whole proof. It then retrieves using the focused outstanding goal and its
live hypotheses, excludes the original premise from the top five, and tries
the first remaining candidate at that node. The entire Lean state is saved
and restored between attempts. This does not ask for a new premise at every
node or give the intervention a separate proof budget.

Both arms share a 250,000-heartbeat / 50-second cap per goal, 16 expansions,
depth five, 64 saved states, and the same original lemma and tactic rules.
The optional query cooperatively checks a deadline after postings reads,
during candidate scoring and around sorting. The allowance is at most
55,000 heartbeats, with a nominal 20,000 reserved for tactics; a query is
skipped if its allowance would be under 5,000. This is a cooperative
deadline, not a promise to stop mid-shard decode. The theorem's global
heartbeat cap remains in force. A local miss is data, not an exception:
the current search can keep using its queued branches. All work is charged
to the original cap. No model weights are changed.

Select 16 goals at pinned ProofNet-Verified and Mathlib revisions: three
each from Artin, Dummit, Herstein, Munkres and Rudin, and one from Axler.
A schema mismatch let prior shortlist IDs into the initial pilot; that pilot
was discarded in full, and every ID it screened was added to the exclusion
set. After correcting the parser, only one fresh Axler candidate passed
elaboration, so the stratum was kept at one without reusing a prior exercise.
Exclude prior screened IDs, exercise siblings and lexical near duplicates. Freeze on
statement elaboration only, before proof search. Both arms use the same
frozen goals, rotate run order by source hash and count only Lean-accepted
proofs passing the axiom audit. The deliberately small Lean regression
fixture of two linked obligations shows where delayed retrieval can change
the result; it does not count toward ProofNet yield.

Reproduce with the previous [shortlist setup](../textbook-shortlist/README.md):
```sh
python -m discovery.textbook_shortlist --residual --lean "$LEAN_WRAPPER" \
  --proofnet "$PROOFNET" --index /tmp/zr-late-index \
  --frozen experiments/textbook-residual-retrieval/frozen-strict.json \
  --out experiments/textbook-residual-retrieval/results-strict.json \
  --checkpoints /tmp/zr-late-pairs
```

## Held-out result

| Outcome on the strict 16 goals | Root top-one | One residual lookup |
|---|---:|---:|
| Lean-accepted proofs passing the axiom audit | 1 | 2 |
| Rejected after search | 14 | 12 |
| Global heartbeat cap | 1 | 2 |
| Median elapsed process time, seconds | 11.49 | 12.07 |

ProofNet-190 passed both arms. In the intervention, a residual lookup
hit the local allowance on that problem, and the proof still passed
without using a second lemma. That is a positive end-to-end control of
the timeout fallback, in addition to the previous failing development
case ProofNet-16, which resumed to all 16 search expansions after a
local deadline hit.

The additional proof, ProofNet-111 (Munkres 16.4), shows that both projections
from a product of topological spaces are open. Both arms selected
`isOpenMap_fst` at the root. The second lookup, at depth three, selected
`isOpenMap_snd` and the winning path used it. Winning depth was four.
The run spent about 3,450 heartbeats on that second lookup. The two
intervention wins preserve the one baseline solve; the one extra global
budget failure (ProofNet-200) did not cost a baseline proof.

This is one paired win and no losses, not a reliable lift estimate or
evidence of improved model weights. Local-deadline states remain
diagnostic and do not count as proofs. Cases with a global timeout can
leave the last search phase unobserved.

## Post hoc width-two control

Once the paired result was known, ran a fixed top-two control across the
same strict 16. It proved the same two cases as delayed retrieval, with one
rather than two global heartbeat failures (median 12.50 seconds). The
extra premise in ProofNet-111 was rank two at the root; both root top-two
and root top-three also closed that case. This identifies the gain as
access to a second relevant lemma on this slice, not evidence that the
delayed retrieval time itself helped. Keep delayed lookup experimental.
The next distinct test is a typed bridge lemma or a held-out goal whose
needed second lemma is absent from the root shortlist.

To repeat the width-two control, add `--top-two-diagnostic` to the command above,
change `--out` to a new file, and use a new checkpoint directory or omit it.
