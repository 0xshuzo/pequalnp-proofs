import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169766 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073692577520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.or, [0, 1]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [10, 5]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
