import PEqualNP.Defs

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_146783 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17149782150669664256 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 5]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 0]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [0]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 8]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 3]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 7]⟩], 11⟩, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
