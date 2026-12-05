import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142585 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073456910320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [4, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [9, 8]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
