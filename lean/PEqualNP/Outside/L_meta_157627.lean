import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157627 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11565420316859564032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [0, 2]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [8, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
