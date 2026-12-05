import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157911 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18375811280117366784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [1, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [8, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
