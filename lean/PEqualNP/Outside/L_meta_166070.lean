import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166070 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085043208160542720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [3, 4]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [11, 8]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
