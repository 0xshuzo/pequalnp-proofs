import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158316 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8319049232756716339 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [8, 1]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 8]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
