import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164579 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3675837813137342463 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [1, 5]⟩, ⟨.and, [2, 5]⟩, ⟨.not, [6]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [8, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
