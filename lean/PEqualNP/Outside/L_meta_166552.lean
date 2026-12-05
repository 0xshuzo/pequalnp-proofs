import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166552 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085043205309530129 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.or, [5, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [11]⟩, ⟨.or, [10, 12]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
