import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151095 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446725016080665736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 4]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 3]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 6]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 6]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 5]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 1]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 9]⟩], 12⟩, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    intro g hg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
