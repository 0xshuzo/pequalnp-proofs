import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150201 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (228487965245439 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [8, 4]⟩, ⟨.not, [9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
