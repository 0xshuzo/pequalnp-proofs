import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168637 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365655862516855807 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 1]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 6]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 3]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 8]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [8]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 2]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 10]⟩], 12⟩, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    intro g hg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
