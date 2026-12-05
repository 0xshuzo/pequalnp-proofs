import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167702 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432294878873954952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [1, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [6, 8]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
