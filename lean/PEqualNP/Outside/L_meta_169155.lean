import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169155 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1230026879504871150 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 0]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 6]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 6]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 8]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [9]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 7]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    intro g hg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
