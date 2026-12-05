import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153452 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8463671074712715264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [5, 4]⟩, ⟨.not, [1]⟩, ⟨.and, [2, 7]⟩, ⟨.not, [0]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 6]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
