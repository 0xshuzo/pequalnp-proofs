import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156228 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4597119466114662348 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.not, [3]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [8, 1]⟩, ⟨.not, [9]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [10, 11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
