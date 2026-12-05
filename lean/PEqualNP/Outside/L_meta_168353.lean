import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168353 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699973509006806101 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [0, 3]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [9, 4]⟩, ⟨.not, [10]⟩, ⟨.or, [7, 11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
