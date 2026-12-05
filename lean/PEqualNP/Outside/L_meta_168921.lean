import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168921 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3326522032690036736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [1, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [8, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
