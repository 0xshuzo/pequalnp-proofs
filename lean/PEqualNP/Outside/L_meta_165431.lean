import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165431 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (73466094202912767 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [1, 3]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [9, 5]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
