import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150137 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (384274327540152183 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [2, 3]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 1]⟩, ⟨.not, [9]⟩, ⟨.or, [8, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
