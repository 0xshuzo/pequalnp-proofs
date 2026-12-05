import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166988 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432387539928940238 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [2, 4]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [3]⟩, ⟨.and, [8, 6]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [1, 11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
