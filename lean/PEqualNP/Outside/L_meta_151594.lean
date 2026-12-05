import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151594 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (432070682126319615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [0, 2]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
