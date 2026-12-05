import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158742 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3473172737276768499 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.or, [1, 3]⟩, ⟨.and, [1, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 2]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 6]⟩, ⟨.not, [11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
