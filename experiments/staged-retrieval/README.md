# Staged premise retrieval in Lean

The shared automation passed 28 of 31 upstream regression goals.
The staged retriever passed all three remaining goals under the
unchanged axiom audit. These are separate results for the two legacy
misses and the new source ranges:

| Residual set | Direct library search | Decomposition alone | Decomposition + automatic rewrites |
|---|---:|---:|---:|
| Two previous misses | 0/2 | 1/2 | 2/2 |
| New ranges, after 28/29 shared passes | 0/1 | 0/1 | 1/1 |
| False controls accepted | 0/2 | 0/2 | 0/2 |

The plain unsigned-shift inequality needed only conversion to natural
numbers: Lean then suggested the relevant monotonicity bound. The two
signed-shift goals needed further rewriting. ZetaReplay chose lemmas
from the imported library by reading the current Lean goal, not from
the earlier hand-written shift proofs. All three successes ended in
the Nat-conversion slot, before the extensionality slot. The run log
retains both rounds of proposed rewrites and Lean's final proof
suggestions. None of the accepted proofs use native SAT evaluation.

Only one new goal remained after the shared baseline, and all three
residual goals are in the bit-vector family. The experiment does not
establish broad transfer, much less an improvement in the trained
model. The right next gate is a larger, pre-screened residual set
spread across several mathematical families. No model weights changed.

[Source ranges and SHA-256 digests](../../discovery/staged/fixtures.json)
· [Protocol](../../docs/staged-retrieval-protocol.md)
· [Attempt log](run.json)
· [Lean sources for residual proofs and counterexamples](certificates.json)

Original goals are from [Lean's Apache-2.0 regression tests at 611c117](https://github.com/leanprover/lean4/tree/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/tests/elab).
Reproduce with the Lean 4.36.0 toolchain:

```sh
git clone --depth 1 --branch v4.36.0 https://github.com/leanprover/lean4.git /tmp/lean4-src
python -m discovery.staged_gate --lean lean --sources /tmp/lean4-src --out /tmp/zr-stage
```
