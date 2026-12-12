-- Extended fixtures; interpreted after the already-published parity context.
def tripleScan : Nat → Nat
  | 0 => 0
  | n + 1 => tripleScan n + (if n % 3 = 2 then n + 1 else 0)

def quarterFee (n : Nat) : Nat := n * n + 3 * (n / 4)

def seventhFee (n : Nat) : Nat := n * n + n / 7
