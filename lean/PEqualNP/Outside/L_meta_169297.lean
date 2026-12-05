import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169297 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641481390718960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [11, 7]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
