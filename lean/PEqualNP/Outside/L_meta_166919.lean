import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166919 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (20973925392223 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [0, 2]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
