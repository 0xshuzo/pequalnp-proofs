import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142466 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (578721384860518536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.and, [2, 5]⟩, ⟨.and, [1, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 7]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
