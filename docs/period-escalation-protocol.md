# Period escalation benchmark protocol

Start with periods 1 through 4. Extend to 5 through 8 only after
rejecting every initial period. For each period m, a supported
formula is a degree-at-most-two polynomial with natural Newton
coefficients in each quotient residue class. The first four
values of a residue must have zero third finite difference.
A nonzero difference is a checkable exclusion witness.

The stride-first policy reads one residue at a time and stops on
the first exclusion witness. The matched prefetch-first policy
reads the first three values for every residue before examining
those witnesses. Both use the same period order, the same
additional check at input 31, and the same universal Lean proof
template. Proof failure is not evidence for a larger period;
an unproved survivor causes abstention.

The observation window is 0 through 31. Controls cover previously
solved periods 1 and 3, a previously unsupported period 7, new
periods 5 and 8, and a mixed two- and three-step fee. A cubic
control is outside the degree-two language regardless of period.
A late surcharge agrees with a simple quadratic throughout the
whole window but diverges at a reserved input of 40. Report that
reserved diagnostic separately from the period selection budgets.
