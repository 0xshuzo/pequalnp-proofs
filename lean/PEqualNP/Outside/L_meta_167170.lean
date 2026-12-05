import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167170 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229710309516165312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 2]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 7]⟩], 13⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · intro x
    have key : ∀ a0 a1 a2 a3 a4 a5 : Bool,
        PEqualNP.CircuitLowerBounds.Circuit.eval
          ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 1]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 6]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 5]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 1]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 2]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 5]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 4]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 7]⟩], 13⟩ [a0, a1, a2, a3, a4, a5] =
        (18229710309516165312 : ℕ).testBit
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
