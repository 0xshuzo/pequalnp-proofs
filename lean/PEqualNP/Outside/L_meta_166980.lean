import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166980 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659513689311846560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [0, 2]⟩, ⟨.not, [2]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 6]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
