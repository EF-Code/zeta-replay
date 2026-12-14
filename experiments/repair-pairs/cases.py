"""Authored Core Lean proof-state families. Never pull training rows from retired evals."""
from dataclasses import dataclass

@dataclass(frozen=True)
class Family:
    name: str
    split: str
    context: str
    chosen: str
    wrong: str
    partial: str

FAMILIES = (
 Family("eq-chain","train","(a b c : {T}) (hab : a = b) (hbc : b = c) : a = c",
        "exact Eq.trans hab hbc","exact Eq.trans hbc hab","apply Eq.trans hab"),
 Family("nat-le-chain","train","(a b c d : Nat) (hab : a + {N} ≤ b) (hbc : b ≤ c) (hd : d ≤ c) : a + {N} ≤ c",
        "exact Nat.le_trans hab hbc","exact Nat.le_trans hab hd","apply Nat.le_trans hab"),
 Family("congruence","train","(a b : {T}) (f g : {T} → Nat) (h : a = b) : f a = f b",
        "exact congrArg f h","exact congrArg g h","apply congrArg f"),
 Family("option-map","train","(a b : Option {T}) (f g : {T} → Nat) (h : a = b) : Option.map f a = Option.map f b",
        "exact congrArg (Option.map f) h","exact congrArg (Option.map g) h","apply congrArg (Option.map f)"),
 Family("product-projection","train","(a b : {T} × {T}) (h : a = b) : a.1 = b.1",
        "exact congrArg Prod.fst h","exact congrArg Prod.snd h","apply congrArg Prod.fst"),
 Family("disjunction-injection","train","(P Q : {T} → Prop) (a b : {T}) (hp : P a) (hq : Q b) : P a ∨ Q a",
        "exact Or.inl hp","exact Or.inr hq","apply Or.inr"),
 Family("iff-direction","train","(P Q : {T} → Prop) (a b : {T}) (h : P a ↔ Q a) (hp : P a) (hq : Q b) : Q a",
        "exact h.mp hp","exact h.mpr hq","apply h.mp"),
 Family("conjunction","train","(P Q : {T} → Prop) (a b : {T}) (hp : P a) (hq : Q a) (hb : P b) : P a ∧ Q a",
        "exact And.intro hp hq","exact And.intro hb hq","constructor\n· exact hp\n· skip"),
 Family("or-elimination","train","(P Q R X : {T} → Prop) (a : {T}) (ho : P a ∨ Q a) (hl : P a → R a) (hr : Q a → R a) (hx : Q a → X a) : R a",
        "exact Or.elim ho hl hr","exact Or.elim ho hl hx","apply Or.elim ho\n· exact hl\n· skip"),
 Family("forall-specialization","train","(P : {T} → Prop) (a b : {T}) (h : ∀ x, P x) : P a",
        "exact h a","exact h b","have hb := h b"),
 Family("existential-witness","validation","(P : {T} → Prop) (a b : {T}) (ha : P a) : ∃ x, P x",
        "exact ⟨a, ha⟩","exact ⟨b, ha⟩","refine ⟨b, ?_⟩"),
 Family("list-right-context","validation","(a b xs ys : List {T}) (h : a = b) : a ++ xs = b ++ xs",
        "exact congrArg (fun z => z ++ xs) h","exact congrArg (fun z => z ++ ys) h","apply congrArg (fun z => z ++ xs)"),
 Family("successor-monotone","validation","(a b d : Nat) (h : a + {N} ≤ b) (hd : a + {N} ≤ d) : (a + {N}).succ ≤ b.succ",
        "exact Nat.succ_le_succ h","exact Nat.succ_le_succ hd","apply Nat.succ_le_succ"),
 Family("contradiction-order","control","(a b : Nat) (h : a + {N} ≤ b) (hne : a + {N} ≠ b) : ¬ b ≤ a + {N}",
        "intro hr\nexact hne (Nat.le_antisymm h hr)","intro hr\nexact hne (Nat.le_antisymm hr h)","intro hr"),
 Family("option-injective","control","(a b c : {T}) (h : some a = some b) (hc : some a = some c) : a = b",
        "exact Option.some.inj h","exact Option.some.inj hc","apply Option.some.inj"),
 Family("and-project","control","(P Q : {T} → Prop) (a : {T}) (h : P a ∧ Q a) : P a",
        "exact h.1","exact h.2","have hq := h.2"),
)
TYPES = ("Nat","Int","Bool","String","Unit × Nat","Option Bool")

def values():
    for f in FAMILIES:
        for i,t in enumerate(TYPES,1):
            yield {"id":f"{f.name}-{i:02}","family":f.name,"split":f.split,
                   "context":f.context.replace("{T}",f"({t})").replace("{N}",str(i)),
                   "chosen":f.chosen,"type_mismatch":f.wrong,"open_goals":f.partial}
