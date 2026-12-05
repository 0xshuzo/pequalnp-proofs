import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156962 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085086035476414464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 5]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [1]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 6]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 8]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 9]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [10]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 4]⟩], 12⟩, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    intro g hg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
