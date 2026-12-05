import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_145533 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (56295568013175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.or, [4, 1]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [8]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
