import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167883 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3327610421127285772 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.not, [1]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 4]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 0]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [2]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 1]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 8]⟩], 11⟩, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    intro g hg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
