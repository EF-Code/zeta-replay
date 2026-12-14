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

Select four goals from each of six textbooks at pinned ProofNet-Verified and
Mathlib revisions. Exclude all earlier screened IDs (including the shortlist
experiment), exercise siblings and lexical near duplicates. Freeze on
statement elaboration only, before proof search. Both arms use the same
frozen goals, rotate run order by source hash and count only Lean-accepted
proofs passing the axiom audit. The deliberately small Lean regression
fixture of two linked obligations shows where delayed retrieval can change
the result; it does not count toward ProofNet yield.

Reproduce with the previous [shortlist setup](../textbook-shortlist/README.md):
```sh
python -m discovery.textbook_shortlist --residual --lean "$LEAN_WRAPPER" \
  --proofnet "$PROOFNET" --index /tmp/zr-late-index \
  --checkpoints /tmp/zr-late-pairs
```
