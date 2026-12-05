import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168664 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (146940975943125514 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [3, 1]⟩, ⟨.and, [6, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 0]⟩, ⟨.not, [2]⟩, ⟨.and, [10, 9]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
