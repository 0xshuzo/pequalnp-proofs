import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144663 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659524728977861290 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.and, [2, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 4]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 6]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 0]⟩, ⟨.or, [12, 8]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
