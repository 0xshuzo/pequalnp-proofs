import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152699 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17577817561821672192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [10, 9]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
