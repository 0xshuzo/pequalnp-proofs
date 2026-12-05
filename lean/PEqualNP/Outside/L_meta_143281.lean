import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143281 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18437173705455828940 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [8, 7]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
