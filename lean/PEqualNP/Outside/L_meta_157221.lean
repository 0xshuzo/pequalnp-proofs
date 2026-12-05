import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157221 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18429010879589695680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [4, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [3, 9]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [11, 10]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
