import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168047 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446639212083014892 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [2, 0]⟩, ⟨.not, [1]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [10, 9]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
