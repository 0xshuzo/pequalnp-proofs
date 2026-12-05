import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147213 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709538765 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.or, [2, 1]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [11, 4]⟩, ⟨.or, [12, 5]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
