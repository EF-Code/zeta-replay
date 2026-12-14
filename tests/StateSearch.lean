import StateSearch

namespace StateSearchTest

opaque Ready : Nat → Prop := fun n => n = 0
opaque Good : Nat → Prop := fun n => n = 0

theorem pack (n : Nat) (hn : Ready n) (hg : Good n) :
    ∃ k, Ready k ∧ Good k := ⟨n, hn, hg⟩

-- Both premises must use the same witness. Ready at the other local
-- value cannot be joined with Good to close the shared obligations.
theorem split (x y : Nat) (hx : Ready x) (_hy : Ready y) (hg : Good x) :
    ∃ k, Ready k ∧ Good k := by
  zr_search pack

theorem negative : True := by
  fail_if_success
    suffices False by contradiction
    zr_search pack
  trivial

end StateSearchTest
