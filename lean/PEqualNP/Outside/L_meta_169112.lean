import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169112 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445331179791641322 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [1, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [8, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
