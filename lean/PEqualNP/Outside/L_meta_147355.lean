import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147355 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12582912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [1, 4]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [8, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [11, 10]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
