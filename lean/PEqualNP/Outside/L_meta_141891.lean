import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141891 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914693847183600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.or, [5, 2]⟩, ⟨.and, [0, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 6]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
