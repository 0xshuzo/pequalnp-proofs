import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166534 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (47851476201963690 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [0, 8]⟩, ⟨.not, [3]⟩, ⟨.and, [9, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
