# Residue-period selection protocol

Test the previous parity mechanism with periods 1 through 4. For
a candidate period m, fit a degree-at-most-two Newton polynomial
in the quotient, separately for every residue. Each fit is based
on the first three quotient values in that residue; coefficients
must be natural numbers.

The incremental policy starts with period 1. It checks the next
one or two quotients through input 4m+1, plus sentinel input 11.
A finite mismatch is checked in Lean before advancing to the next
period; exact interpolation yielding a negative coefficient is
recorded separately as a grammar rejection. A candidate surviving
those checks gets a universal Lean proof attempt. The policy
does not try more periods solely because a proof search failed.

The comparator opens the full observation window 0 through 17
up front and selects the smallest supported period consistent
with it. Both arms have at most 18 distinct observations and up
to four Lean adjudications per task. Observation counts are
logical query counts, not timings. Either arm abstains if no
supported grammar survives or Lean does not accept the proof.

The benchmark reuses the plain charge, odd count, and period-three
fee from the earlier parity experiment. New fixtures are a
period-three scan with increasing contributions, a quarterly fee,
and a fee whose seventh-step dependence is outside the tested
period range. Keep the synthesis and proof checks distinct. This
is a finite period selector, not open-ended grammar discovery.
