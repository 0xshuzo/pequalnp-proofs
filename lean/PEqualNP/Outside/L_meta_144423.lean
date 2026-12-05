import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144423 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974415777468305152 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.or, [3, 5]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [2]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [9, 7]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
