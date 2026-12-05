import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150197 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388630848405418 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [0, 5]⟩, ⟨.not, [1]⟩, ⟨.and, [7, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 6]⟩, ⟨.or, [10, 3]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
