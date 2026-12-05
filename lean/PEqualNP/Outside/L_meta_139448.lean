import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139448 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12321755120571230975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.not, [3]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [0, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
