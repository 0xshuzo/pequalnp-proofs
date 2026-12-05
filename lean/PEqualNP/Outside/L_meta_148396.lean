import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_148396 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073659019456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [4, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [10, 5]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
