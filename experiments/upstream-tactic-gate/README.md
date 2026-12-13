# Upstream Lean tactic gate, v4.36.0

On 28 independently authored regression goals from six source files,
ordinary Lean automation solved **26/28**. Neither the fixed extra
tactics nor a statement-based router added a proof under the existing
axiom allowlist. In a separate post-run diagnostic, explicit library
rewrites closed both misses without expanding that allowlist.

| Portfolio | Goals proved | Of the two shared misses |
|---|---:|---:|
| Shared `simp_all`, `omega`, `grind` plus `rfl` | 26/28 | 0/2 |
| Any one fixed specialist: `exact? +grind`, `ac_rfl`, `bv_decide`, or `norm_cast` | 26/28 | 0/2 |
| Statement-routed specialist | 26/28 | 0/2 |
| Library-rewrite diagnostic (post-run) | Not rerun on the 26 | 2/2 |

The two residual goals both involve symbolic right shifts. Lean's
`bv_decide` elaborated proofs, but their axiom audits named a native
certificate check. That check puts the compiler in the trusted base;
it is excluded here, not evidence of a false proof. The diagnostic
instead reduces unsigned shift order to a Nat inequality, and signed
shift of all ones to equality at each bit. It checks both exact goals,
versions with arbitrary bit width, and counterexamples to two false
variants. The diagnostic was written after inspecting the failures and
is not part of the frozen policy's score.

## Reproduce

The [manifest](../../discovery/upstream/fixtures.json) records source
ranges and exact file hashes from
[Lean at revision 611c117](https://github.com/leanprover/lean4/tree/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/tests/elab).
Selected regression goals are public and may be biased toward built-in
tactics. They are not a blind benchmark or a representative sample.
The goal is used verbatim apart from replacing the declaration name.
Upstream test statements are from Lean's Apache-2.0 source tree.

```sh
git clone --depth 1 --branch v4.36.0 https://github.com/leanprover/lean4.git /tmp/lean4-src
python -m discovery.upstream_gate --lean lean --sources /tmp/lean4-src --out /tmp/upstream-tactic-gate
lean experiments/upstream-tactic-gate/ShiftReplay.lean
```

[Per-attempt log](run.json) · [Accepted candidate files](certificates.json) ·
[Kernel-audited shift replay](ShiftReplay.lean).

The next comparison needs a larger residual set with more than one
kind of failure. Keep generic automation and the axiom audit enabled;
measure new proof search against a fixed residual subset instead of
counting the goals Lean already closes. No model training took place.
