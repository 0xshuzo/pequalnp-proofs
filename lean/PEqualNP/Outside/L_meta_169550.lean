import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169550 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085048728619515646 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [0, 2]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [4, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [10, 6]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
