import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170451 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085043209351721215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [0, 5]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [5, 3]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [10, 2]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
