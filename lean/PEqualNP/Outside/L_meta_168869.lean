import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168869 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18431257216121633480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [3, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [9, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
