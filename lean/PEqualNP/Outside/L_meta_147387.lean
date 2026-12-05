import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147387 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966857988877056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [1, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [10, 3]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
