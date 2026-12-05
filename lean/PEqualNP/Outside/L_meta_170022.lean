import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170022 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297827180586467328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.not, [3]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [9, 5]⟩, ⟨.and, [10, 0]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [11, 12]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
