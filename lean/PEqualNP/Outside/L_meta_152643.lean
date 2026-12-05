import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152643 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14755143424794217676 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [2, 5]⟩, ⟨.and, [6, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 1]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
