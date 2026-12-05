import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165755 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398611856119037952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [3, 1]⟩, ⟨.not, [0]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [11, 4]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
