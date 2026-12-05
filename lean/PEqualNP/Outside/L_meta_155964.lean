import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155964 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (196623 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [4, 1]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [2, 8]⟩, ⟨.not, [9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
