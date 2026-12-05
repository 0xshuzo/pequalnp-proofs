import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156922 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398892232452079615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 3]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [6]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [0]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 8]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 7]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [10]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    intro g hg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
