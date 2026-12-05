import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150170 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18379189048506842895 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [5]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [9, 7]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
