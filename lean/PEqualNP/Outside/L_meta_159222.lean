import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_159222 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8593211442 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 2]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 5]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 0]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 1]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 9]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [10]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    intro g hg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
