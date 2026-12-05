import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169275 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12321754025348999680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [3, 4]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [9, 6]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
