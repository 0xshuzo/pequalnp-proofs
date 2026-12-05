import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141906 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073706143744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.or, [3, 1]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 5]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
