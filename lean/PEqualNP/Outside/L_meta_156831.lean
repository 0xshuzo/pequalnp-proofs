import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156831 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889326379050254528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [4]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [10, 1]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
