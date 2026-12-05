import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143615 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3684563666837053986 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [6, 8]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
