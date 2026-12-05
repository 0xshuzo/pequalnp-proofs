import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155975 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17072197226902364396 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.not, [3]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [11, 9]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
