
import Lean

set_option linter.unusedSimpArgs false

def costPairs : Nat → Nat
  | 0 => 0
  | n + 1 => costPairs n + n

def constantWork : Nat → Nat
  | 0 => 0
  | n + 1 => constantWork n + 5

def oddWork : Nat → Nat
  | 0 => 0
  | n + 1 => oddWork n + (2 * n + 1)

def strideWork : Nat → Nat
  | 0 => 0
  | n + 1 => strideWork n + (List.replicate (3 * n + 2) ()).length + 1

def rectangleWork (n : Nat) : Nat := (List.replicate n (n + 2)).sum

def squareWork : Nat → Nat
  | 0 => 0
  | n + 1 => squareWork n + n * n

def delayedWork (n : Nat) : Nat := 2 * n + (if n < 8 then 0 else 1)

def reverseCost (n : Nat) : Nat := (List.replicate (n + 3) ()).reverse.length
def appendCost (n : Nat) : Nat :=
  ((List.replicate n ()) ++ (List.replicate (2 * n + 2) ())).length
def mapSumCost (n : Nat) : Nat :=
  ((List.replicate n (n + 1)).map (fun x => x + 2)).sum

theorem proof_rectangleWork_retrieval_1 (n : Nat) : rectangleWork n = 3 * n + 2 * (costPairs n) := by
  induction n with
  | zero => decide
  | succ n ih => simp only [constantWork, oddWork, strideWork, rectangleWork, squareWork, delayedWork, costPairs, List.length_replicate, Nat.succ_mul, Nat.mul_succ, Nat.add_mul, Nat.mul_add, reverseCost, appendCost, mapSumCost, List.sum_replicate_nat] at ih ⊢ <;> omega

theorem proof_rectangleWork_ablation_summary (n : Nat) : rectangleWork n = 3 * n + 2 * (costPairs n) := by
  induction n with
  | zero => decide
  | succ n ih => simp only [constantWork, oddWork, strideWork, rectangleWork, squareWork, delayedWork, costPairs, List.length_replicate, Nat.succ_mul, Nat.mul_succ, Nat.add_mul, Nat.mul_add, reverseCost, appendCost, mapSumCost, List.sum_replicate_nat] at ih ⊢ <;> omega

theorem proof_reverseCost_retrieval_1 (n : Nat) : reverseCost n = 3 + n := by
  induction n with
  | zero => decide
  | succ n ih => simp only [constantWork, oddWork, strideWork, rectangleWork, squareWork, delayedWork, costPairs, List.length_replicate, Nat.succ_mul, Nat.mul_succ, Nat.add_mul, Nat.mul_add, reverseCost, appendCost, mapSumCost, List.reverse_replicate] at ih ⊢ <;> omega

theorem proof_reverseCost_ablation_summary (n : Nat) : reverseCost n = 3 + n := by
  induction n with
  | zero => decide
  | succ n ih => simp only [constantWork, oddWork, strideWork, rectangleWork, squareWork, delayedWork, costPairs, List.length_replicate, Nat.succ_mul, Nat.mul_succ, Nat.add_mul, Nat.mul_add, reverseCost, appendCost, mapSumCost, List.reverse_replicate] at ih ⊢ <;> omega

theorem proof_appendCost_retrieval_3 (n : Nat) : appendCost n = 2 + 3 * n := by
  induction n with
  | zero => decide
  | succ n ih => simp only [constantWork, oddWork, strideWork, rectangleWork, squareWork, delayedWork, costPairs, List.length_replicate, Nat.succ_mul, Nat.mul_succ, Nat.add_mul, Nat.mul_add, reverseCost, appendCost, mapSumCost, List.length_replicate, List.length_append, List.replicate_append_replicate] at ih ⊢ <;> omega

theorem proof_appendCost_ablate_0 (n : Nat) : appendCost n = 2 + 3 * n := by
  induction n with
  | zero => decide
  | succ n ih => simp only [constantWork, oddWork, strideWork, rectangleWork, squareWork, delayedWork, costPairs, List.length_replicate, Nat.succ_mul, Nat.mul_succ, Nat.add_mul, Nat.mul_add, reverseCost, appendCost, mapSumCost, List.length_append, List.replicate_append_replicate] at ih ⊢ <;> omega

theorem proof_appendCost_ablate_1 (n : Nat) : appendCost n = 2 + 3 * n := by
  induction n with
  | zero => decide
  | succ n ih => simp only [constantWork, oddWork, strideWork, rectangleWork, squareWork, delayedWork, costPairs, List.length_replicate, Nat.succ_mul, Nat.mul_succ, Nat.add_mul, Nat.mul_add, reverseCost, appendCost, mapSumCost, List.replicate_append_replicate] at ih ⊢ <;> omega

theorem proof_appendCost_ablation_summary (n : Nat) : appendCost n = 2 + 3 * n := by
  induction n with
  | zero => decide
  | succ n ih => simp only [constantWork, oddWork, strideWork, rectangleWork, squareWork, delayedWork, costPairs, List.length_replicate, Nat.succ_mul, Nat.mul_succ, Nat.add_mul, Nat.mul_add, reverseCost, appendCost, mapSumCost, List.replicate_append_replicate] at ih ⊢ <;> omega

theorem proof_mapSumCost_retrieval_3 (n : Nat) : mapSumCost n = 4 * n + 2 * (costPairs n) := by
  induction n with
  | zero => decide
  | succ n ih => simp only [constantWork, oddWork, strideWork, rectangleWork, squareWork, delayedWork, costPairs, List.length_replicate, Nat.succ_mul, Nat.mul_succ, Nat.add_mul, Nat.mul_add, reverseCost, appendCost, mapSumCost, List.sum_replicate_nat, List.map_replicate, List.Perm.sum_nat] at ih ⊢ <;> omega

theorem proof_mapSumCost_ablate_2 (n : Nat) : mapSumCost n = 4 * n + 2 * (costPairs n) := by
  induction n with
  | zero => decide
  | succ n ih => simp only [constantWork, oddWork, strideWork, rectangleWork, squareWork, delayedWork, costPairs, List.length_replicate, Nat.succ_mul, Nat.mul_succ, Nat.add_mul, Nat.mul_add, reverseCost, appendCost, mapSumCost, List.sum_replicate_nat, List.map_replicate] at ih ⊢ <;> omega

theorem proof_mapSumCost_ablation_summary (n : Nat) : mapSumCost n = 4 * n + 2 * (costPairs n) := by
  induction n with
  | zero => decide
  | succ n ih => simp only [constantWork, oddWork, strideWork, rectangleWork, squareWork, delayedWork, costPairs, List.length_replicate, Nat.succ_mul, Nat.mul_succ, Nat.add_mul, Nat.mul_add, reverseCost, appendCost, mapSumCost, List.sum_replicate_nat, List.map_replicate] at ih ⊢ <;> omega

theorem delayedWork_retrieval_negative : ¬ (delayedWork 8 = 2 * 8) := by decide

#print axioms proof_rectangleWork_retrieval_1
#print axioms proof_rectangleWork_ablation_summary
#print axioms proof_reverseCost_retrieval_1
#print axioms proof_reverseCost_ablation_summary
#print axioms proof_appendCost_retrieval_3
#print axioms proof_appendCost_ablate_0
#print axioms proof_appendCost_ablate_1
#print axioms proof_appendCost_ablation_summary
#print axioms proof_mapSumCost_retrieval_3
#print axioms proof_mapSumCost_ablate_2
#print axioms proof_mapSumCost_ablation_summary
#print axioms delayedWork_retrieval_negative
