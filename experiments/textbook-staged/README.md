# Staged application of frozen textbook hints

This is a **retrospective CPU tactic diagnostic** on the same 13 cases and
statement-derived hints in [the textbook intervention](../textbook-transfer).
The base model and adapter were not loaded or changed, and no reference proof
bodies enter the solver. The extra stages are general tactics, not worked
example scripts. None of these cases is a fresh transfer holdout.

The matched comparison uses the same residual finisher (assumption, reflexivity,
bounded elimination and bounded library search). Compare ordinary application,
the same stages with an irrelevant Boolean lemma, the nominated lemma with
direct application but no rewrite, and the nominated lemma with directed
rewrites of the goal or context in either direction. The last comparison adds
only rewrite branches. All arms have the same 250,000-heartbeat and 50-second
wall caps; each `exact?` call is capped at 16,000 heartbeats. A timeout is not a
rejected proof. Each proof uses a fresh Lean process and the previous kernel
axiom audit.

## Mechanism control

The self-contained list-reversal control was accepted only in the nominated
rewrite arm; ordinary, irrelevant and nominated application without rewrites
were rejected. This control checks behavior, not textbook transfer.
On ProofNet 30, the nominated rewrite really did expose

```lean
orderOf x ∣ 2 ↔ orderOf x = 1 ∨ orderOf x = 2
```

in a separate minimal-import trace. Generic `exact?` rejected that residual;
`apply Nat.dvd_prime` followed by `decide` produced a kernel-accepted proof.
The latter is a post-hoc worked diagnostic, not an automated solve. This pins
the miss in this specific case downstream of using the original hint: another
library lemma has to be found, then its numeric side condition discharged.

## Reproduce

Use the [pinned ProofNet/Lean setup](../textbook-transfer#reproduce), including
the same imported modules, and run from this repository:

```sh
python -m discovery.textbook_staged --lean "$LEAN" --proofnet "$PROOFNET" \
  --workers 3 --out /tmp/textbook-staged.json
LEAN_BIN="$LEAN" python -m unittest discover -s tests -p test_textbook_staged.py
```

## Single-case partial-application replay

Raw `apply?` did propose the needed second lemma first, but its exploratory
output admitted the proof and was **audit-rejected**. The
[single-case probe](partial-probe.json) extracted only well-formed simple
declaration names, regenerated a proof using at most four candidates, and
closed the residual side conditions without accepting the suggestion's tactic
text. The first replay, for `Nat.dvd_prime`, was kernel-accepted after
`decide` established primality of 2. This is a new automated replay of one
known diagnostic with minimal imports, not part of the four-arm score or
evidence of held-out transfer.

```sh
python -m discovery.textbook_partial_probe --lean "$LEAN" --proofnet "$PROOFNET" \
  --out /tmp/textbook-partial-probe.json
```

## Four-arm retrospective result

| Arm | Kernel-accepted | Rejected | Heartbeat cap | Wall timeout |
| --- | ---: | ---: | ---: | ---: |
| Ordinary | 0 | 10 | 0 | 3 |
| Irrelevant lemma | 0 | 13 | 0 | 0 |
| Nominated lemma, no rewrites | 0 | 11 | 2 | 0 |
| Nominated lemma, rewrites | 0 | 11 | 2 | 0 |

All 52 scheduled attempts are in [the receipt](results.json). The three ordinary
wall timeouts occurred early during a cold, resource-constrained run, so the
wall statuses are not a comparative latency result. The nominated arms hit
heartbeat limits on the same cases (Artin 184 and Rudin 352). In particular,
this narrow staged stack did not reprove the prior stack's one textbook win;
keep the prior portfolio rather than replacing it. The new single-case
partial-suggestion recovery is separate from this score. A useful next test
would prospectively evaluate kernel-replayed partial suggestions and targeted
leaf solvers on new statement-only problems with equal per-arm budgets.
