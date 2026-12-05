import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151645 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365019232651182079 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.not, [3]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.not, [5]⟩, ⟨.or, [8, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
