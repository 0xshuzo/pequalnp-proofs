import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153989 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398892595511068672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [10, 8]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
