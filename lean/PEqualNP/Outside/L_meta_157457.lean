import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157457 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9991951186023940096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 3]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 2]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 3]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 0]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [9]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 10]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 0]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    intro g hg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
