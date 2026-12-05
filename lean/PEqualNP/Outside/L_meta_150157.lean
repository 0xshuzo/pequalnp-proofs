import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150157 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1082287799685940485 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [3, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [8, 2]⟩, ⟨.not, [9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
