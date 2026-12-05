import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158518 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (93823560602948 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.or, [5, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [0, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [7, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
