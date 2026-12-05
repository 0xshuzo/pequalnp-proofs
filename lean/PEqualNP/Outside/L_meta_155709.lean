import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155709 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1089606402399272959 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [4, 0]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [9, 2]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
