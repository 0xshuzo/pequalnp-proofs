import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164910 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229723555184311380 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [2, 1]⟩, ⟨.and, [6, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [10, 6]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
