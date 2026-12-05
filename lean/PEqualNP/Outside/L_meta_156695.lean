import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156695 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12614493562931814400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.or, [5, 2]⟩, ⟨.and, [0, 3]⟩, ⟨.not, [2]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [6, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
