import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169032 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16496374199966691054 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [0, 1]⟩, ⟨.not, [2]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [9, 5]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 6]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
