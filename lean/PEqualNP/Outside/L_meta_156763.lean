import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156763 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (176613350178815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [0, 2]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [4]⟩, ⟨.not, [5]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
