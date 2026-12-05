import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141216 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374873400070932480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.or, [5, 1]⟩, ⟨.or, [4, 0]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [8, 3]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
