import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158024 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777214865023743 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [8, 3]⟩, ⟨.not, [9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
