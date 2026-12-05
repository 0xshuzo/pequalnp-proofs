import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152913 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872295449986845900 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.or, [4, 1]⟩, ⟨.and, [5, 2]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 6]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
