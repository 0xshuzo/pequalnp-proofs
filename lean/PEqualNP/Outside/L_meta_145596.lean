import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_145596 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829382473362095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.or, [5, 2]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [0]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
