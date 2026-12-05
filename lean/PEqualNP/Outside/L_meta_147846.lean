import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147846 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699974363705298175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [4]⟩, ⟨.or, [3, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [9, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
