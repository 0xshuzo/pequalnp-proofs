import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170371 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4957414046342858191 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [0, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.not, [1]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 6]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
