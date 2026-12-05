import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155044 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14829735428366270668 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [2, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 1]⟩, ⟨.not, [3]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [10, 5]⟩, ⟨.and, [11, 8]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
