import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158560 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17207128280553750528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [0, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [5]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [10, 4]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
