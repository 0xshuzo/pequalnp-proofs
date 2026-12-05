import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166488 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777068265701461 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [5, 1]⟩, ⟨.not, [3]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [9, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
