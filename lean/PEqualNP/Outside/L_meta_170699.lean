import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170699 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18376375329516158975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [5, 0]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [7]⟩, ⟨.not, [4]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [10, 3]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
