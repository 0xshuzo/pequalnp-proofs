import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151649 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4222189343543295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [2, 3]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
