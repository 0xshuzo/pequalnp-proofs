import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_161371 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (287949996391661568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [1, 2]⟩, ⟨.not, [4]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [8, 3]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 5]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
