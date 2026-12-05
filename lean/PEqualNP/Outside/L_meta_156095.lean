import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156095 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (187647121861290 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [2, 3]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [7, 4]⟩, ⟨.not, [0]⟩, ⟨.or, [9, 8]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
