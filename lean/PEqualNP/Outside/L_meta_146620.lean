import PEqualNP.Defs

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_146620 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070856769535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 4]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [3]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 7]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 4]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [6]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 8]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
