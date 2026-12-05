import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169349 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446727580179480831 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [1, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [7, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [3, 9]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
