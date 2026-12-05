import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164838 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14714105506192097535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [3, 1]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [8, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
