import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_140688 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11601168186501758975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.and, [5, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [8, 7]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
