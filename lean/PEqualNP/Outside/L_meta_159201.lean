import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_159201 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11529392063145574400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [0, 2]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [10, 5]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
