import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169733 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659530246663421887 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [4, 5]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [8, 2]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 0]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
