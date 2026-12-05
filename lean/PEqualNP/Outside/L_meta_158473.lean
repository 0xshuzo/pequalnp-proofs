import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158473 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2701107455 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [10, 5]⟩, ⟨.not, [11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
