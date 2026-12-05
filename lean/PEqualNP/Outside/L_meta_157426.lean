import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157426 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829379609723135 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.or, [3, 5]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [5, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 8]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
