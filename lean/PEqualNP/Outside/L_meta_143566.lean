import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143566 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229723555195318512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.or, [5, 4]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [8, 2]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
