import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_140574 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3472451922566357152 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [1, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [4, 0]⟩, ⟨.and, [9, 8]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
