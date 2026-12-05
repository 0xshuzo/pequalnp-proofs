import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_148941 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (268394495 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.or, [4, 0]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [8, 5]⟩, ⟨.not, [9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
