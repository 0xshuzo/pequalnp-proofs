import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146424 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4194368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [5, 0]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [2, 1]⟩, ⟨.not, [8]⟩, ⟨.and, [10, 9]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
