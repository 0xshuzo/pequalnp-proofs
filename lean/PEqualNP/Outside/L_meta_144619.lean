import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144619 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072783186120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.or, [0, 2]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [8, 5]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
