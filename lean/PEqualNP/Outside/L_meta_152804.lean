import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152804 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1230327123488735232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [0, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [7, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
