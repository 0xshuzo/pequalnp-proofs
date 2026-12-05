import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169419 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (280920925994879 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [9, 4]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
