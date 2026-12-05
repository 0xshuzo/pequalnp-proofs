import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156056 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689011044769857536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.not, [1]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 4]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 7]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 7]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 3]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 0]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 7]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 5]⟩], 13⟩, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    intro g hg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
