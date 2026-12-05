import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158411 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3674993590929666867 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [3]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [8, 1]⟩, ⟨.not, [9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
