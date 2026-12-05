import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141397 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17289230664678223791 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.and, [4, 1]⟩, ⟨.not, [2]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [8, 0]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
