import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158038 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12105851720232337408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [0, 3]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [7, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
