import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151810 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (900719117022003 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 4]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 5]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 4]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 7]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 4]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 10]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 11]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [12]⟩], 13⟩, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    intro g hg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
