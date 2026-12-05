import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139904 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216961208476692223 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [3, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
