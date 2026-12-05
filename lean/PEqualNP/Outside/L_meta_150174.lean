import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150174 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71776849222369535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.or, [0, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [8, 3]⟩, ⟨.not, [9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
