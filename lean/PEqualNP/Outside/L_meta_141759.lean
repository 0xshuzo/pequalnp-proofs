import PEqualNP.Defs

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_141759
theorem tableIndex_succ {n : ℕ} (x : Fin (n + 1) → Bool) :
    tableIndex x = tableIndex (fun i : Fin n => x i.castSucc)
      + (if x (Fin.last n) = true then 2 ^ n else 0) := by
  unfold tableIndex
  rw [Fin.sum_univ_castSucc]
  rfl

theorem tableIndex_lt : ∀ {n : ℕ} (x : Fin n → Bool), tableIndex x < 2 ^ n := by
  intro n
  induction n with
  | zero => intro x; simp [tableIndex]
  | succ n ih =>
    intro x
    rw [tableIndex_succ, pow_succ]
    have := ih (fun i : Fin n => x i.castSucc)
    split <;> omega

theorem testBit_tableIndex : ∀ {n : ℕ} (x : Fin n → Bool) (i : Fin n),
    Nat.testBit (tableIndex x) i = x i := by
  intro n
  induction n with
  | zero => intro x i; exact i.elim0
  | succ n ih =>
    intro x i
    have hlt := tableIndex_lt (fun i : Fin n => x i.castSucc)
    rw [tableIndex_succ]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.val_last]
      by_cases h : x (Fin.last n) = true
      · simp only [h, ↓reduceIte]
        rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
        rfl
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.add_zero, Nat.testBit_lt_two_pow hlt]
    · have hj : (j.castSucc : ℕ) = (j : ℕ) := rfl
      rw [hj]
      by_cases h : x (Fin.last n) = true
      · simp only [h, ↓reduceIte]
        rw [Nat.add_comm, Nat.testBit_two_pow_add_gt j.isLt]
        exact ih _ j
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.add_zero]
        exact ih _ j

def circuit : Circuit := ⟨[⟨.or,[4,2]⟩,⟨.and,[1,6]⟩,⟨.not,[7]⟩,⟨.and,[3,8]⟩],9⟩
theorem circuitOK : FanInTwo circuit := by
  simp [FanInTwo,circuit]
theorem evaluated (x : Fin 6 → Bool) : circuit.eval (List.ofFn x) = ((x 3) && (!((x 1) && ((x 4) || (x 2))))) := by
  simp [circuit,Circuit.eval,Circuit.wires,GateOp.eval,List.ofFn_succ]
theorem word : ∀ k : Fin 64, ((k.val.testBit 3) && (!((k.val.testBit 1) && ((k.val.testBit 4) || (k.val.testBit 2))))) = (3675006566022528768 : Nat).testBit k.val := by decide +kernel
end PEqualNP.Outside.L_meta_141759

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem PEqualNP.Outside.L_meta_141759 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3675006566022528768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_141759.circuit,PEqualNP.Outside.L_meta_141759.circuitOK,by decide,?_⟩
  intro x
  let k : Fin 64 := ⟨tableIndex x,PEqualNP.Outside.L_meta_141759.tableIndex_lt x⟩
  have atBit (j : Fin 6) : k.val.testBit j.val = x j := PEqualNP.Outside.L_meta_141759.testBit_tableIndex x j
  have h := PEqualNP.Outside.L_meta_141759.word k
  rw [show k.val.testBit 1 = x 1 from atBit 1,show k.val.testBit 2 = x 2 from atBit 2,show k.val.testBit 3 = x 3 from atBit 3,show k.val.testBit 4 = x 4 from atBit 4] at h
  exact (PEqualNP.Outside.L_meta_141759.evaluated x).trans h
