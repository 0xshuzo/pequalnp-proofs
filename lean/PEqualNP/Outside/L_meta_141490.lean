import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141490 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14762180552616168703 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.or, [3, 0]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 1]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
