import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165857 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6131087115210325823 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [0, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [9, 6]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
