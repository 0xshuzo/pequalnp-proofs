import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168387 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1239353233520137011 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [0, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [8, 1]⟩, ⟨.not, [9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
