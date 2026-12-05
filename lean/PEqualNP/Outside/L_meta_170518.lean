import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170518 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (275955843136000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.or, [0, 2]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [4, 5]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
