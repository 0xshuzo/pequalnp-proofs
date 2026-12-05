import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142305 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5862630360405 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.or, [3, 0]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [8, 0]⟩, ⟨.not, [9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
