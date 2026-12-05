import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152348 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361652519188625920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 3]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [4]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 3]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 7]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 2]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 8]⟩], 11⟩, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    intro g hg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
