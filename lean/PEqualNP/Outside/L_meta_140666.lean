import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_140666 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743343565111295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.and, [5, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [8, 4]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
