import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153446 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12288221703670104192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [5, 2]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [10, 9]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
