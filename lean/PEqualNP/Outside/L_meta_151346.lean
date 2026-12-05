import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151346 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441375075967749324 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 2]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 1]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 3]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 1]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 7]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 9]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    intro g hg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
