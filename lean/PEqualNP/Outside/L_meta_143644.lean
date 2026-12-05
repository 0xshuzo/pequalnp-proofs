import PEqualNP.Defs

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_143644 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687779573189824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 2]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 6]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 7]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 4]⟩], 9⟩, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
