import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_171046 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446706535695384576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 2]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [0]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 5]⟩], 12⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · intro x
    have key : ∀ a0 a1 a2 a3 a4 a5 : Bool,
        PEqualNP.CircuitLowerBounds.Circuit.eval
          ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 2]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [0]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 6]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 1]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 4]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 5]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 5]⟩], 12⟩ [a0, a1, a2, a3, a4, a5] =
        (18446706535695384576 : ℕ).testBit
          ((if a0 = true then 2 ^ 0 else 0) + (if a1 = true then 2 ^ 1 else 0) +
            (if a2 = true then 2 ^ 2 else 0) + (if a3 = true then 2 ^ 3 else 0) +
            (if a4 = true then 2 ^ 4 else 0) + (if a5 = true then 2 ^ 5 else 0)) := by
      decide
    have e1 : List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5] := by
      simp [List.ofFn_succ]
    rw [e1]
    unfold PEqualNP.MetaComplexity.tableIndex
    beta_reduce
    rw [Fin.sum_univ_six]
    exact key (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
