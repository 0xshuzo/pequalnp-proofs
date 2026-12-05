import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164833 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1008806316765872128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [0, 1]⟩, ⟨.not, [4]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
