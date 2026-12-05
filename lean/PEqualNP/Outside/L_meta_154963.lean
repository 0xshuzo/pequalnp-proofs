import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154963 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446463474922881228 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [4, 5]⟩, ⟨.or, [4, 1]⟩, ⟨.not, [3]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [9, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
