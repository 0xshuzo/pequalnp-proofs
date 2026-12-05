import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141530 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (67044351 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  exact ⟨⟨[⟨.and, [4, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [12, 5]⟩, ⟨.not, [13]⟩], 14⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
