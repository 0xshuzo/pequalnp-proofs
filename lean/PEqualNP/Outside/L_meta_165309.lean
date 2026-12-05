import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165309 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14073748837761024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [2, 0]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [0, 8]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [11, 4]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
