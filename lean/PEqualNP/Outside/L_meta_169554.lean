import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169554 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914691000715079 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [1, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [9, 7]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
