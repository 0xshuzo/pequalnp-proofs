import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158809 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148820850496045052 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [1, 3]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [0, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 7]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
