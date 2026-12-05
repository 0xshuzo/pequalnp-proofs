import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142208 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709538304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.and, [1, 3]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [8, 4]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
