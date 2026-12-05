import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170226 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374836016675588096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [1, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [10, 3]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
