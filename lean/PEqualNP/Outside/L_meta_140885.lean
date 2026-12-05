import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_140885 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18230286513738808574 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.not, [3]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [8, 1]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
