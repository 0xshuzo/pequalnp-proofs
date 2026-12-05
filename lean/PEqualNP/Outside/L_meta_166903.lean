import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166903 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398892597510930227 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [3]⟩, ⟨.and, [9, 7]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 8]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
