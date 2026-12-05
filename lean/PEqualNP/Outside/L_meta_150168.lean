import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150168 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6655295901103095036 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.and, [0, 2]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 7]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
