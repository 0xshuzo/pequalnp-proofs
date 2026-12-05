import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158089 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2242616001606672223 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.and, [1, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [9, 2]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
