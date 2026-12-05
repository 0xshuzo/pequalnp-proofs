import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156199 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216923606033550472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [3, 0]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [9, 7]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [11, 7]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
