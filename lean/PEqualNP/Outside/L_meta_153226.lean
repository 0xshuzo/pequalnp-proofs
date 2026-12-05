import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153226 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914691371261277 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [1, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [5, 2]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [0, 9]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
