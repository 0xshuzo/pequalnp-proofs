import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166363 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281479272792081 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨⟨[⟨.or, [3, 0]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [10, 11]⟩, ⟨.not, [12]⟩], 13⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
