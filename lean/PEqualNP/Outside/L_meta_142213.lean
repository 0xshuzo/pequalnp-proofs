import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142213 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818292661682080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.and, [2, 0]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [8, 3]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
