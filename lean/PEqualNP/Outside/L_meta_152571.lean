import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152571 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17207409746957565952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [0, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 4]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 5]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
