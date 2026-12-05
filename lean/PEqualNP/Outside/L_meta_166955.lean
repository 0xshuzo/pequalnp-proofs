import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166955 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216960842248006144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [0, 4]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [10, 9]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
