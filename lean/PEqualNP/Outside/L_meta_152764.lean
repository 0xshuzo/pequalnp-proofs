import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152764 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18017488182969019050 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [2, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [3]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 7]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
