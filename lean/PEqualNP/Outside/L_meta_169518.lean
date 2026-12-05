import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169518 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (150482769184989 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.or, [0, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 4]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
