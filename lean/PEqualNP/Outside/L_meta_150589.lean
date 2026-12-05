import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150589 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9570296096043827 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 1]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
