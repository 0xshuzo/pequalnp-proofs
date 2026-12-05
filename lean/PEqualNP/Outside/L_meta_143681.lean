import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143681 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441958924659370666 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.or, [3, 1]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [7, 8]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
