import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144134 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361588494379515904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.or, [1, 4]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [5, 7]⟩], 8⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
