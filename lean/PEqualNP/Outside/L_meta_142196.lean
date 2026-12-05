import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142196 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073708503040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.or, [5, 3]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 5]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
