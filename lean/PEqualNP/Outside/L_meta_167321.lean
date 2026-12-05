import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167321 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446639209398599840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.and, [2, 0]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [3]⟩, ⟨.or, [9, 8]⟩, ⟨.not, [6]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [12, 7]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
