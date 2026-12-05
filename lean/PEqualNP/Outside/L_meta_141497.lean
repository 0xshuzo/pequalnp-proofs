import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141497 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17433981653976478193 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 2]⟩], 8⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
