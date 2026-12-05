import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147407 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18070693508863229952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [1, 3]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [10, 9]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
