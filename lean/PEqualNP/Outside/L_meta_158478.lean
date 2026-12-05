import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158478 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17068642591708282880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [1, 0]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [10, 7]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
