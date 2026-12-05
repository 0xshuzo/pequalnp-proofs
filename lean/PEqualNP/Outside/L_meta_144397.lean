import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144397 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (47851476195737760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [5, 2]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [9, 6]⟩, ⟨.and, [10, 0]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
