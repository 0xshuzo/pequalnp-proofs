import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152683 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18302626683758269951 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [0, 3]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [7, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [6, 9]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
