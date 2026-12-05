import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170711 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574286229409103872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [2, 0]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [11, 6]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
