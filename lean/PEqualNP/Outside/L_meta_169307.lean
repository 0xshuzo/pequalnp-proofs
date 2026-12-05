import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169307 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57421774656946380 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [3]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [1, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
