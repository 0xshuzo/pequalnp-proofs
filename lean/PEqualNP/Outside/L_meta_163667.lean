import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_163667 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914694099828221 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [1, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [5]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [0]⟩, ⟨.or, [9, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
