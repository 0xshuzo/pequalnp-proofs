import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_148012 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771749606609898496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [3, 4]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [10, 9]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
