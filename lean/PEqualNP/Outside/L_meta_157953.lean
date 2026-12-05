import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157953 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446727516357968064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 1]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 2]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 7]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 2]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 8]⟩], 10⟩, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    intro g hg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
