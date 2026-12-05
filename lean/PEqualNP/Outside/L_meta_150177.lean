import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150177 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889313185432854495 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [0, 2]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 7]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
