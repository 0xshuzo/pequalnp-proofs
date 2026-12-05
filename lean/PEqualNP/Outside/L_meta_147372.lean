import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147372 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1095216661503 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [1, 5]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [9, 8]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
