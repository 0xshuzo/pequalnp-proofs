import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158060 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5523327877120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [0, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [7, 5]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 8]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
