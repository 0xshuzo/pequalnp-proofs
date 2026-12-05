import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144539 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1426063360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.or, [0, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [4, 3]⟩, ⟨.and, [8, 7]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
