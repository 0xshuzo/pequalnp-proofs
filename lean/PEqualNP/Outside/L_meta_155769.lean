import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155769 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641480329937136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [5, 1]⟩, ⟨.not, [3]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [10, 2]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
