import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143924 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17072280788506026144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.and, [0, 2]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [8, 7]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
