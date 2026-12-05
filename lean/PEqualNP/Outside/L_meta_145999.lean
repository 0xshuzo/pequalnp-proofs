import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_145999 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348814956609535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.and, [3, 2]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [7, 1]⟩, ⟨.not, [8]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
