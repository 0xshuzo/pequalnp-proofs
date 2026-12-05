import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164636 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085102592586891263 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [1, 4]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [9, 2]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
