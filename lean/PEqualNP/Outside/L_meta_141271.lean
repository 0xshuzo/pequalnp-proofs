import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141271 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348814738567936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.or, [5, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [1]⟩, ⟨.and, [7, 8]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
