import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152777 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1112396530435 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.and, [0, 3]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [9, 4]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
