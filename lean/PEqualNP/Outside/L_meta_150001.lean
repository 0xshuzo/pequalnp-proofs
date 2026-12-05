import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150001 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18378908608617250815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 2]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [6]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 3]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 8]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [5]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    intro g hg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
