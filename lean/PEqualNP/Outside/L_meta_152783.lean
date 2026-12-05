import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152783 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6592774821375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [2, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [8, 4]⟩, ⟨.not, [9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
