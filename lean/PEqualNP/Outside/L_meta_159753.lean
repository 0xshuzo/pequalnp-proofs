import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_159753 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441883867241429930 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 0]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
