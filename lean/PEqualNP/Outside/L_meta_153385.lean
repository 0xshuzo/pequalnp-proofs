import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153385 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (93441308556540 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [0, 5]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [2, 1]⟩, ⟨.not, [8]⟩, ⟨.and, [10, 9]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
