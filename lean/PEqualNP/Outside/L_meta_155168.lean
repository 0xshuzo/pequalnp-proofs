import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155168 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18014486474606530560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.not, [0]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 0]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 3]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 4]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 6]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 0]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 9]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    intro g hg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
