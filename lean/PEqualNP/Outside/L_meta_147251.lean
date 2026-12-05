import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147251 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446567464654296405 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.not, [0]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [9, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
