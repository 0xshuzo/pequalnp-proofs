import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152645 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757394382844841728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.or, [5, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [9, 8]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
