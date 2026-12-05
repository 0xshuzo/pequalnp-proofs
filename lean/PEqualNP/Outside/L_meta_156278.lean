import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156278 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18230851671305551616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [0, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 2]⟩, ⟨.not, [8]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 1]⟩, ⟨.and, [11, 3]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
