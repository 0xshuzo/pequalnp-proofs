import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169215 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6917352006269009920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.and, [0, 2]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [9, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
