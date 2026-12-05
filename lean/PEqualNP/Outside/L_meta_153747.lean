import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153747 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12288221703829454848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 5]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 4]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 1]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 7]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 0]⟩], 10⟩, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    intro g hg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
