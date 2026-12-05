import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156886 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14758014568340914176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [2, 3]⟩, ⟨.and, [4, 1]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [11, 5]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
