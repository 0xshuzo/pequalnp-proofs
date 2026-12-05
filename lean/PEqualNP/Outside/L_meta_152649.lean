import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152649 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1296756313224577279 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.or, [0, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 4]⟩, ⟨.not, [3]⟩, ⟨.or, [8, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
