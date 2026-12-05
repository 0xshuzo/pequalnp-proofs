import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169205 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (747327467905048415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [0, 2]⟩, ⟨.not, [0]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 6]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
