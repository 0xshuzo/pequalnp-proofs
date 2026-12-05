import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_145919 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521884549509360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.and, [0, 4]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [8, 2]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
