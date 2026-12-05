import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156149 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14915921966102740992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 3]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [2]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 5]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [2]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 1]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 10]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    intro g hg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
