import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152844 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (47851476185317375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.not, [3]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [5, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [10, 9]⟩, ⟨.not, [11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
