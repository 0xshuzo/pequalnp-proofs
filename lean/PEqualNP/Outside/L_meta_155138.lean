import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155138 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6773413836847316991 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.not, [1]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 6]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 4]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 0]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 8]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 4]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 3]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [12]⟩], 13⟩, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    intro g hg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
