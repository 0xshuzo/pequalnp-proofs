import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154723 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650321731758762 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 1]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [6]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 5]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 8]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 5]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 0]⟩], 11⟩, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    intro g hg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
