import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170733 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297828652412808960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [2, 5]⟩, ⟨.not, [0]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [3, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [10, 9]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
