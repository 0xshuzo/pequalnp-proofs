import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151221 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743854663073740 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.or, [1, 3]⟩, ⟨.not, [5]⟩, ⟨.and, [2, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [6, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
