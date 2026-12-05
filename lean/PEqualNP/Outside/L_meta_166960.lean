import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166960 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17678305661849825280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 2]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [0]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 4]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 9]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 10]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 10]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 6]⟩], 13⟩, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    intro g hg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
