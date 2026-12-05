import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168057 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297919894613851388 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [0, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [10, 8]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
