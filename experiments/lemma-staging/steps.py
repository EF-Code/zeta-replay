"""Trusted useful-lemma applications and independent reference suffixes."""
STEPS = {
    "list-image-filter": (
        "obtain ⟨x, hx, heq⟩ := List.mem_map.mp h",
        "exact ⟨x, (List.mem_filter.mp hx).1, heq⟩"),
    "list-filter-union": (
        "have ha := (List.mem_filter.mp h).1",
        "exact (List.mem_append.mp ha).resolve_left hx"),
    "list-shifted-index": (
        "rw [List.getElem?_append_right (by omega)]",
        "congr 1\nomega"),
    "list-mapped-tail": (
        "rw [List.getElem?_map, List.getElem?_append_right (by omega)]",
        "congr 2\nomega"),
    "nat-gcd-projection": (
        "have ha := Nat.dvd_trans h (Nat.gcd_dvd_left a b)",
        "exact Nat.dvd_add ha (Nat.dvd_trans ha (Nat.dvd_mul_right a t))"),
    "nat-gcd-converse": (
        "have hk := Nat.dvd_gcd h₁ h₂",
        "exact Nat.dvd_antisymm h₃ hk"),
    "nat-shifted-power": (
        "apply Nat.pow_dvd_pow",
        "omega"),
    "nat-small-mod-sum": (
        "rw [Nat.mod_eq_of_lt h]",
        "rw [Nat.mod_eq_of_lt (a := a) (by omega : a < m), Nat.mod_eq_of_lt (a := b) (by omega : b < m)]"),
    "option-map-witness": (
        "obtain ⟨n, hn, he⟩ := Option.map_eq_some_iff.mp h",
        "omega"),
    "option-bind-total": (
        "obtain ⟨n, hn, hy⟩ := Option.bind_eq_some_iff.mp h",
        "exact ⟨n, hn, hf n y hy⟩"),
    "option-bind-missing": (
        "apply Option.bind_eq_none_iff.mp h",
        "exact hx"),
    "option-default": (
        "have hh := Option.getD_map f d x",
        "simpa only [hd] using hh"),
    "fin-reversed-injective": (
        "have hxy := Fin.rev_inj.mp h",
        "exact congrArg Fin.val hxy"),
    "fin-unequal-projections": (
        "intro he\nhave heq := Fin.ext he",
        "exact h heq"),
    "fin-bounded-add": (
        "rw [Fin.val_add]",
        "exact Nat.mod_eq_of_lt h"),
    "fin-reflection-sum": (
        "rw [Fin.val_rev]",
        "have h := x.isLt\nomega"),
}
