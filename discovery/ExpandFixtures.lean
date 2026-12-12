-- Additional fixtures for the bounded escalation comparison.
def fifthMeter (n : Nat) : Nat := n * n + 2 * (n / 5)
def braidedMeter (n : Nat) : Nat := n * n + n / 2 + n / 3
def eighthMeter (n : Nat) : Nat := n * n + n / 8
def cubicMeter (n : Nat) : Nat := n * n * n
def lateMeter (n : Nat) : Nat := n * n + (if n < 40 then 0 else 1)
