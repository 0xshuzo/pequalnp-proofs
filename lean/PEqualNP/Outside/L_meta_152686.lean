import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152686 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365874665330834175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.not, [4]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 3]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
