import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166566 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2459715994334702250 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [2, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [4, 1]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [0, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
