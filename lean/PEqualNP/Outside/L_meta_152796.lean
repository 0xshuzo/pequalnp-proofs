import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152796 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148923521689279837 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [0]⟩, ⟨.or, [9, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
