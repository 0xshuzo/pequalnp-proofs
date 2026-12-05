import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_145317 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229724659001916925 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.or, [4, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [8, 1]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
