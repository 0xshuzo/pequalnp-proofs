import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170357 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689292597055966429 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [0, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [1, 5]⟩, ⟨.not, [10]⟩, ⟨.and, [9, 11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
