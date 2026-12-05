import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146054 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388338792857344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.and, [0, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [8, 3]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
