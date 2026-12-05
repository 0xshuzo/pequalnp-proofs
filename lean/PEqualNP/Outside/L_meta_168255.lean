import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168255 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446519773337420031 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.not, [3]⟩, ⟨.or, [9, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
