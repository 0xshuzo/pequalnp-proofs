import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155175 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927554084502434032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [4, 0]⟩, ⟨.not, [5]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [10, 9]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
