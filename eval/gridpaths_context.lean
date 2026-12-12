import Lean

namespace ZetaProbe

inductive Step where
  | down
  | right
  deriving DecidableEq, Repr

open Step

def rights : List Step → Nat
  | [] => 0
  | down :: xs => rights xs
  | right :: xs => rights xs + 1

def downs : List Step → Nat
  | [] => 0
  | down :: xs => downs xs + 1
  | right :: xs => downs xs

-- Count each ordered pair consisting of a right step followed by a down step.
def area : List Step → Nat
  | [] => 0
  | down :: xs => area xs
  | right :: xs => area xs + downs xs

inductive Turn : List Step → List Step → Prop where
  | swap (pre post : List Step) :
      Turn (pre ++ down :: right :: post) (pre ++ right :: down :: post)

inductive Chain : Nat → List Step → List Step → Prop where
  | zero (xs : List Step) : Chain 0 xs xs
  | step {n : Nat} {xs ys zs : List Step} :
      Turn xs ys → Chain n ys zs → Chain (n + 1) xs zs

end ZetaProbe
