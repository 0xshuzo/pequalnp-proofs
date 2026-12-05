import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144321 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (263882790666240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.and, [3, 2]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [8, 5]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
