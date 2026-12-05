import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157738 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829379609722890 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.or, [2, 3]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [5]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 0]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
