import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167014 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829747831585791 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [1, 5]⟩, ⟨.not, [0]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
