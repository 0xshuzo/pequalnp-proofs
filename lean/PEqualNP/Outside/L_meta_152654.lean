import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152654 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829382473038762 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [5]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [11, 0]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
