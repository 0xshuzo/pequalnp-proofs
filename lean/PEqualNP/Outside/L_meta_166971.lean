import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166971 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (93823561717077 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [5, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [9, 0]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
