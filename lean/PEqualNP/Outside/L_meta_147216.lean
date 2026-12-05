import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147216 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650104120060586 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [3, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [9, 0]⟩, ⟨.or, [10, 4]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
