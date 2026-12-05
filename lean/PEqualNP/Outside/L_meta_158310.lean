import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158310 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (68399467110593523 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [3, 5]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [2, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [6, 10]⟩, ⟨.not, [11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
