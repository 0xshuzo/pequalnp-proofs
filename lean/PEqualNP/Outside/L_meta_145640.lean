import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_145640 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18230567992205233407 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [2, 5]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [3]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [9]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
