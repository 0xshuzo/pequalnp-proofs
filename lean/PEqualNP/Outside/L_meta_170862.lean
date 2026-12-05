import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170862 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18230006134029156351 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [1, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [8, 5]⟩, ⟨.not, [9]⟩, ⟨.or, [6, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
