import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_163464 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17063273451801845760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.and, [0, 3]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [9, 6]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [12, 11]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
