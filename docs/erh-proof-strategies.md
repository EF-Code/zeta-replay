# What ZetaReplay can take from the ERH proof

**Scope.** OpenAI's December 11, 2026 [manuscript][paper] gives a proof of
the Extended Riemann Hypothesis for Dedekind zeta functions of all number
fields. It includes the classical Riemann hypothesis via the rational
field. See the [formalization scope][scope] for the distinct Hecke and
Artin statements. [Sutherland's independent report][mit] and
[Rubinstein's report][waterloo] document successful builds, statement
comparisons, axiom audits and independent kernel checks. That evidence is
for the stated Lean targets, not a substitute for mathematical reading
or an account of the model's private discovery process.

## The reusable strategy

**Translate proof roles, not just symbols.** Sections 1.2 and 2 start
from Stepanov's method as simplified by Bombieri. Instead of looking
directly for a proof about zeros, the manuscript asks how the object
doing the work in a point-counting argument might be replaced in
arithmetic. It tries a Vandermonde determinant: equal columns modulo
a prime force divisibility; distinct evaluation points independently
ensure the determinant is nonzero. The naive bound is too weak. The
paper then uses a tensor construction rather than treating the
first analogy as a finished proof. The analogical dictionary ties a
local gain, a global cost and a separate nondegeneracy condition to
different proof obligations.

**Give the two sides a checkable interface.** Section 2 and Parts II–VI
build local prime-by-prime estimates and an independent construction
that makes an opposing quantity large. The tag test in Sections 9–10
and 12 is a bridge: construction can check it without directly
evaluating the local tensor functional. The low- and high-digit
theorems (17.1 and 20.1) supply the inputs to the digit theorem (13.2).
The upper and lower bounds for the same object are incompatible under
the off-critical-line-zero hypothesis. This supports testing reusable
intermediate *statements*, not just trying extra root lemmas.

## Two controlled tests

1. **Retrieve from the residual obligation.** Use the indexed top-one
   arm as control. Let the experimental arm perform one additional
   retrieval for a selected stuck goal after a useful transition,
   charged to the original budget. Restore the entire Lean state so
   dependent obligations retain their shared metavariables. Record the
   new premise, what changed, and whether the final theorem closes.
   Compare on fresh goals rather than turning the shortlist cohort into
   a second holdout.
2. **Propose a bridge lemma before executing tactics.** On a separate
   checked exercise suite, give both arms the same hints and compute.
   The control searches directly; the intervention proposes a typed
   intermediate statement and must prove it before reusing it. A toy
   case is a Vandermonde determinant on distinct integers: separate
   nonvanishing, duplicate columns after reduction modulo a prime,
   and the ring-map step back to integer divisibility. Compare on new
   exercises with the same proof roles but different objects or
   operations, not near-copies of this worked example. Require the
   original goal, all side conditions, and any proposed bridge theorem
   to check in Lean; report paired closed proofs, not just plausible
   intermediate goals.

Use the published ERH proof as development material, not as a clean
evaluation target if any of it enters retrieval or training. None of
the proposed tests asks ZetaReplay to reproduce ERH, and none of the
results of the current shortlist study are evidence that its adapter
improved.

[paper]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf
[scope]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md
[mit]: https://math.mit.edu/~drew/erh/
[waterloo]: https://www.math.uwaterloo.ca/~mrubinst/openai_erh/
