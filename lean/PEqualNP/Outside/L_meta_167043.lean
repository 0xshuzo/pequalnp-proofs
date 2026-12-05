import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167043 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (47851477611336960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [0, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.not, [5]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [9, 7]⟩, ⟨.not, [6]⟩, ⟨.and, [11, 10]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
