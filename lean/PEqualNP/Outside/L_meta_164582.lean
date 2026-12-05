import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164582 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709515635 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [10, 5]⟩, ⟨.not, [1]⟩, ⟨.or, [11, 12]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
