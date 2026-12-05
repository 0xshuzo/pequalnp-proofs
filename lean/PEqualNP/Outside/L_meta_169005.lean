import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169005 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (216228857240363520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [0, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [1, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 3]⟩, ⟨.and, [10, 6]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
