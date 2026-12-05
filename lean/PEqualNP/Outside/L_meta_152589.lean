import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152589 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4088656819 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [0, 3]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [9, 5]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
