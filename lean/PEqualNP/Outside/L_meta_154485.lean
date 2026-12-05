import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154485 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17926842203712843776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.or, [2, 0]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [8, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
