import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154551 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13416990966925146674 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [0, 2]⟩, ⟨.and, [0, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 1]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 6]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
