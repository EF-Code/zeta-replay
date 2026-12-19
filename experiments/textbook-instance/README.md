# Instance-first proof search

This [separate source lock](manifest.json) uses seven elementary group-theory statements from pinned ProofNet-Verified, disjoint by ID from all earlier benchmark cohorts. The treatment tries local instance synthesis and direct use of assumptions before a shared native portfolio. It does not use hint retrieval or reference proofs. This tests whether recognizing typeclass obligations helps more than spending another slot on root candidates.

Both arms run under one fresh Lean process per goal with a 250,000-heartbeat and 50-second cap, with order balanced by input digest. Statement elaboration and independent verification are not counted as search. Use the [same pinned setup](../textbook-equal#equal-total-budget-native-lean-vs-audited-root-replay):

```sh
python -m discovery.textbook_instance --lean "$LEAN" --proofnet "$PROOFNET" \
  --manifest experiments/textbook-instance/manifest.json --out /tmp/textbook-instance.json
```
