import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_145898 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6149102338368864255 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [2, 0]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [9, 0]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
