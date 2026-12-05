import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146629 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6187195872193107413 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [5, 2]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [8, 6]⟩, ⟨.not, [0]⟩, ⟨.or, [10, 9]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
