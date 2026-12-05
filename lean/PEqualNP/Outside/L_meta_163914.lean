import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_163914 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422687345700014216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.or, [3, 0]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [11, 1]⟩, ⟨.or, [12, 10]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
