import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155701 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3526318509103461375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [1, 3]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 6]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
