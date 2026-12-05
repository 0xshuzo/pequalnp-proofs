import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169327 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073444519987 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [1, 3]⟩, ⟨.and, [2, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 6]⟩, ⟨.not, [5]⟩, ⟨.and, [9, 10]⟩, ⟨.not, [11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
