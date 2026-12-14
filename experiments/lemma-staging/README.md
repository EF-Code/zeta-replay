# Frozen-model proof staging

Reuse the same 16 held-out goals from the lemma-hint pilot. For every goal,
Lean checks one hand-selected starter that names the useful lemma, runs
`trace_state` after it, and checks a separate suffix that completes the
same proof. The prefix sometimes adds a derived hypothesis rather than
rewriting the target. All cases have exactly one genuinely changed open
goal state at the split. The examples remain evaluation-only.

- **Apply:** the model sees the original state and the typed useful lemma,
  and emits a starter. A complete proof passes outright. For a non-closing
  starter, the strongest application signal is that it names the lemma
  and the fixed reference suffix completes it. This is deliberately strict
  and can miss useful prefixes with different hypothesis names. Separately
  count named, executable prefixes that reach a changed open state without
  any unexpected Lean error; that weaker signal does not prove sufficiency.
- **Residual:** the model sees the state after the verified starter, but
  not the starter script, reference suffix, or lemma card. Lean checks
  the frozen starter followed by the model continuation.
- **Symbolic sanity check:** apply the same fixed tactic sequence to the
  original and staged goals. This uses built-in Lean automation and is
  not a compute-matched model comparison. Its purpose is to see whether
  the staging made some continuation work mechanically easy.

Both model conditions reuse the same pinned base and adapter (disabled
for the base), one greedy attempt of up to 64 tokens, and the same proof
checker. Application and residual tests are separate tasks, not scores
on identical prompts. Comparison with the previously frozen original
goal-state benchmark is on the same cases, not newly independent goals.

```sh
d=experiments/lemma-staging
python "$d/stage.py" --lean /path/to/lean freeze
python "$d/stage.py" --lean /path/to/lean symbolic
python experiments/lemma-oracle/infer.py "$d/generations.json" --prompts "$d/prompts.json" --batch 16
python "$d/stage.py" --lean /path/to/lean score "$d/generations.json" "$d/scores.json"
```

## Post hoc executable bridge

`bridge.py` separately tries one bounded symbolic action at a time using
only the supplied declaration name and up to eight local names from the
original goal context. Actions are `apply`, `rw`, `simp only`, or a new
fact from a one-argument application, including `.mp`/`.mpr` as
applicable. All branches use the same fixed closer or fall back to that
closer on the unmodified goal. The bridge never sees the hand-staged
prefixes or reference suffixes. Compare no hint, related hint, and useful
hint. This is a same-cohort prototype with an oracle declaration, not a
measurement of a live retriever or a new holdout result.

```sh
python "$d/bridge.py" --lean /path/to/lean
```
