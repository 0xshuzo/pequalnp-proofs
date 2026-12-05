import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165406 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14754017507706732543 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [5, 4]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [8, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [10, 9]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
