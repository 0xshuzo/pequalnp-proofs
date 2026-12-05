import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150076 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6849798076535607055 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [5, 3]⟩, ⟨.not, [2]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 0]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 7]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
