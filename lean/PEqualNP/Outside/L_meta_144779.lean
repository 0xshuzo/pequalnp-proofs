import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144779 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17726157138213994495 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [3, 5]⟩, ⟨.not, [2]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [8, 0]⟩, ⟨.not, [9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
