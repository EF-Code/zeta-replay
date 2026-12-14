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

def OnlyZero (n : Nat) : Prop := n = 0
def OnlyOne (n : Nat) : Prop := n = 1

theorem packExclusive (n : Nat) (h0 : OnlyZero n) (h1 : OnlyOne n) :
    ∃ k, OnlyZero k ∧ OnlyOne k := ⟨n, h0, h1⟩

-- A restored frontier must not mix assignments for a shared unknown.
theorem incompatibleWitnesses (_h0 : OnlyZero 0) (_h1 : OnlyOne 1) : True := by
  fail_if_success
    have _bad : ∃ k, OnlyZero k ∧ OnlyOne k := by
      zr_search packExclusive
    trivial
  trivial

end StateSearchTest

namespace ShortlistTest

inductive Seed : Nat → Prop where
  | zero : Seed 0

inductive Target (n : Nat) : Prop where
  | fromSeed : Seed n → Target n

theorem irrelevant : Seed 0 := Seed.zero

theorem transfer (n : Nat) (s : Seed n) : Target n := Target.fromSeed s

-- Rank two is applicable, rank one is not; this also exercises restoring its
-- residual goal with the proof term's metavariables still connected.
example (n : Nat) (s : Seed n) : Target n := by
  zr_probe_search irrelevant, transfer

-- Reusing the successful application cannot combine different witnesses.
inductive Left : Nat → Prop where
  | zero : Left 0
inductive Right : Nat → Prop where
  | one : Right 1
theorem witness (n : Nat) (l : Left n) (r : Right n) : ∃ k, Left k ∧ Right k :=
  ⟨n, l, r⟩
example (l : Left 0) (r : Right 1) : True := by
  fail_if_success
    have invalid : ∃ k, Left k ∧ Right k := by
      zr_probe_search irrelevant, witness
    trivial
  trivial

end ShortlistTest

namespace ResidualTest

@[irreducible] def Hidden (n : Nat) : Prop := n = n

theorem closeHidden (n : Nat) : Hidden n := by simp [Hidden]

inductive Wrapped (n : Nat) : Prop where
  | wrap : Hidden n → Wrapped n

theorem bridge (n : Nat) (h : Hidden n) : Wrapped n := Wrapped.wrap h

open Lean Elab Tactic

elab "zr_fixture_late" : tactic =>
  ZetaReplay.runPremiseSearch #[mkIdent `bridge] false
    (some (pure ("ranked", some `closeHidden)))

-- The second premise closes the actual residual obligation.
example : Wrapped 5 := by
  fail_if_success zr_search bridge
  zr_fixture_late

end ResidualTest
