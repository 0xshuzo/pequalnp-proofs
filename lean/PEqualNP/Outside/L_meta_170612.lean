import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170612 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974468760164752861 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [2, 4]⟩, ⟨.not, [0]⟩, ⟨.not, [6]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [10, 1]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
