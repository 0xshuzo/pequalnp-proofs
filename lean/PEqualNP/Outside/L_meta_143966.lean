import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143966 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (983055 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.or, [2, 5]⟩, ⟨.not, [6]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 8]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
