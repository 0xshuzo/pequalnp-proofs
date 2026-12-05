import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_145580 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771806773497036799 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.and, [5, 1]⟩, ⟨.and, [4, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 8]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
