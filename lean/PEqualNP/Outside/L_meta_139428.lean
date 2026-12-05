import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139428 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13892690936171643084 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.and, [1, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [1, 8]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
