import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150900 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216979900174355660 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [1, 0]⟩, ⟨.and, [6, 4]⟩, ⟨.not, [4]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [7, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
