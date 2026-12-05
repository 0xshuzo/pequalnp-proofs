import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143323 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217020519322694451 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.and, [5, 2]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [7, 1]⟩, ⟨.not, [8]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
