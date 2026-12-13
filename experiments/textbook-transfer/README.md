# Frozen textbook lemma intervention

This diagnostic compares the same bounded Lean application tactics with and
without a supplied Mathlib declaration. It does not run or modify the
released Qwen adapter, train a model, or estimate neural transfer.

## Protocol

The source is [ProofNet-Verified](https://github.com/marcusm117/ProofNet-Verified)
at `57c4e00534b242138713909050dcaf2162e34c4b`, with Lean 4.34.0 and Mathlib
`5ed2965256430c3649e86755f9576b54eca72435`. The cohort is six theorem statements
each from Artin, Axler, Dummit–Foote, Herstein, Munkres, and Rudin, selected
by a stable SHA-256 ordering of the standalone statement-only files.
Unsupported source wrappers and files not ending in a bare proof placeholder
are screened out before hashing. Informal text and reference proof bodies
are not provided to any proof attempt. Where an exercise is present more
than once across books, do not count the rows as independent evidence.

To fit the runner, a fixed list of Mathlib imports replaces the umbrella
`import Mathlib`; the theorem statements and remaining prelude are unchanged.
Non-elaborating rows are excluded rather than counted as proof failures,
and this is not a full ProofNet-Verified score. Each statement is first
elaborated in a disposable process. The temporary axiom from that process
is not made available to any proof attempt. A stronger ordinary baseline
uses simplification, arithmetic, `grind`, library search, and kernel decision.

On residual cases with suitable statement-derived hints, compare ordinary
application, the same tactic portfolio with an irrelevant Boolean fact,
and the same tactic portfolio with one manually selected Mathlib declaration.
A separate directed application arm tests whether telling Lean to use the
same declaration explicitly helps. Hints were chosen from goals and Mathlib,
not from upstream reference proofs, and frozen before the paired attempts.
Cases without a nominated hint or with a missing declaration are not evidence
against application. A Lean kernel audit rejects admissions and permits only
`propext`, `Quot.sound`, and `Classical.choice`. Per-arm budgets are 250,000
heartbeats and a 50-second process timeout; the two local-fact controls
differ from ordinary application only by the introduced declaration.

## Results

Of 36 pinned statements, 33 elaborated with the recorded imports. The
screening baseline solved 3 and left 30 unsolved (26 rejected, 4 timed out).
Thirteen of those had preselected, elaborating hints and entered the paired
comparison. The other 17 were not part of the intervention and are not
failures of the hinted solver.

| Paired arm | Kernel-accepted proofs | Rejected | Heartbeat budget |
| --- | ---: | ---: | ---: |
| Ordinary application | 0 | 12 | 1 |
| Irrelevant Boolean fact | 0 | 12 | 1 |
| Supplied relevant candidate | 1 | 11 | 1 |
| Directed use of the same declaration | 1 | 12 | 0 |

The only rescue was ProofNet 352: a uniformly continuous function sends
Cauchy sequences to Cauchy sequences. Supplying
`UniformContinuous.comp_cauchySeq` let the same application portfolio prove
it. The directed arm proved the same goal and did not add another solve.
Both hint-handling paths passed a positive Boolean canary. The run also
verified that an admitted proof is rejected.

There is stronger positive evidence of an application gap on specific
cases: the hand-written controls for Axler 17 and Dummit–Foote 30 use the
**same supplied declaration** as the failed automatic arm, but add an
explicit witness/application or a rewrite and a divisibility lemma. Artin
184 needs explicit conjugating-witness selection. Herstein 82 illustrates
a different failure: the frozen candidate has a finiteness premise not
provided by the goal, so its negative result does not establish an
application failure. The hand-written proof instead uses a different
library lemma. All four controls were kernel-checked and excluded from
the automated score.

**Interpretation:** Improve proof application and decomposition first on
this bounded tactic stack. Lemma supply helped once, but better supply
alone is not sufficient. The hint set is small, human-selected, and not
certified sufficient on every case. This does not establish how much
better retrieval would help across the full benchmark or inside the
published Qwen adapter.

[Cohort and exclusions](cohort.json) · [Frozen hints](hints.json) ·
[Paired outcomes and certificates](results.json) ·
[Worked diagnostic controls](worked-controls.json)

## Reproduce

Use a fresh ProofNet-Verified checkout and its pinned Lean toolchain. Give
the runner that checkout as `--proofnet`. From ZetaReplay, with both checkouts
available:

```sh
modules=$(python -c 'from discovery.textbook_transfer import MODULES; print(*MODULES)')
(cd "$PROOFNET" && lake exe cache get $modules)
export LEAN_PATH="$(cd "$PROOFNET" && lake env printenv LEAN_PATH)"
python -m discovery.textbook_transfer --lean "$LEAN" --proofnet "$PROOFNET" --out /tmp/textbook
python -m discovery.textbook_transfer --lean "$LEAN" --proofnet "$PROOFNET" --out /tmp/textbook \
  --hints experiments/textbook-transfer/hints.json
```

The hand-written diagnostic controls in `worked-controls.json` are
post-screen proofs written from the statements, not additional automated
successes or hints given to the paired arms. To replay one, pass the
recorded tactic string and the corresponding source row to
`discovery.textbook_transfer.render`, then run Lean on that generated
file with the same `LEAN_PATH`. The final `#print axioms` command emits
the audit evidence.
