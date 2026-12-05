import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147005 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9223512777564405760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [3, 1]⟩, ⟨.and, [9, 2]⟩, ⟨.and, [8, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
