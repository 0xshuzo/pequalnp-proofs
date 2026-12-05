import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158150 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (723613659247069898 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [0, 2]⟩, ⟨.not, [4]⟩, ⟨.and, [1, 7]⟩, ⟨.not, [2]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 6]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
