import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156327 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (573776435 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [8]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
