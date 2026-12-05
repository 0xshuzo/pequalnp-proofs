import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150215 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14355442871304432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [1, 5]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 8]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
