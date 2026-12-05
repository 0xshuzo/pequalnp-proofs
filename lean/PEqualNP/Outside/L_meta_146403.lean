import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146403 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281449206906880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [0, 2]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [4, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 5]⟩, ⟨.and, [11, 8]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
