import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146410 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18443360820596308730 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  exact ⟨⟨[⟨.or, [0, 4]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [9, 8]⟩, ⟨.not, [10]⟩, ⟨.or, [3, 11]⟩, ⟨.and, [12, 6]⟩, ⟨.or, [13, 2]⟩], 14⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
