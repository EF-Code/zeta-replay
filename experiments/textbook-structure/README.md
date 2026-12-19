# Structural decomposition on a separate frozen cohort

The companion depth experiment compares two retrieval policies. This one tests a different intervention: break proof-state structure before asking the same native tactics to close the resulting goals. Its five manually reviewed public ProofNet-Verified formal statements (real analysis, topology, and one ring identity) are disjoint by case ID from the 14-goal depth comparison and previous registered cases. Only statements with placeholder proof bodies are passed to Lean.

The ordinary arm runs the exact shared native control from the depth experiment. The second arm adds general constructor and extensionality branches; both arms have one Lean process with the same fixed heartbeat and wall-time caps. Their order is digest-balanced. No model, learned weights, retrieved premise or reference proof is used. Every accepted script is independently replayed and axiom-audited.

With the [depth setup](../textbook-depth), run:

```sh
python -m discovery.textbook_structure --lean "$LEAN" --proofnet "$PROOFNET" \
  --manifest experiments/textbook-structure/manifest.json --out /tmp/textbook-structure.json
```

The small matched pilot can identify new valid proofs but cannot justify a frontier-performance claim.

## Result

[Final receipt](results.json): both arms proved **0/5**, and all five goals elaborated. The decomposition arm had one heartbeat cap and one wall timeout; the ordinary arm rejected all five. This is not a latency measurement, and it gives no evidence for switching to the structural variant.
