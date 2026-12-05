import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158274 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (63051219431588032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [4, 1]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [3]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [10, 7]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
