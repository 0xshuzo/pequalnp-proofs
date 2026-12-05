import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168862 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442508690478071808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 2]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 1]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 1]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [8]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 5]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 10]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 3]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 6]⟩], 13⟩, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    intro g hg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
