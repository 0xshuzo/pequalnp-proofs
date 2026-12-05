import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166835 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14920371756233363215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [0, 5]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [2, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 8]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
