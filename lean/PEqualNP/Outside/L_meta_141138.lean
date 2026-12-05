import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141138 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3940709804408846 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [2, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 0]⟩, ⟨.not, [3]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [9, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
