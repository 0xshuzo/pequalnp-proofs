import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168411 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3530805610905796863 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [1, 4]⟩, ⟨.and, [5, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [9, 3]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
