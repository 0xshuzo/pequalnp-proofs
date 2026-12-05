import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167765 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446655769181925375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 3]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 6]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [4]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [0]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 9]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 10]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    intro g hg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
