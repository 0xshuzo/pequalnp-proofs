import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147451 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (68 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.and, [1, 0]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [9, 5]⟩, ⟨.or, [10, 7]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 1]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
