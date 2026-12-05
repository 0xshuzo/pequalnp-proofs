import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150361 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829382540405418 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.or, [2, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [9, 0]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
