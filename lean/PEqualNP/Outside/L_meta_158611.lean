import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158611 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974415773995421647 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [4]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [9, 7]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
