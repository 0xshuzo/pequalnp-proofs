import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153325 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3688504376926675488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [5, 4]⟩, ⟨.not, [1]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [7, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
