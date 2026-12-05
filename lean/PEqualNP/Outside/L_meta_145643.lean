import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_145643 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829382470806016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.and, [4, 1]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [8, 0]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
