import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168940 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13489274845626861568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [1]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [9, 7]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
