import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170015 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974187293811605505 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.or, [1, 3]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [2]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [10, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
