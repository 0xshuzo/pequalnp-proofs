import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150520 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374403900703044852 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.not, [2]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 6]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [0]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 1]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 7]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 9]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 2]⟩], 12⟩, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    intro g hg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
