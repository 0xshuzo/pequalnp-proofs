import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166197 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974415777481871054 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.or, [5, 4]⟩, ⟨.not, [2]⟩, ⟨.not, [7]⟩, ⟨.not, [8]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [11, 1]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
