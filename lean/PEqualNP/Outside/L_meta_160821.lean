import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_160821 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5787213827062976849 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.or, [1, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [0]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [9, 12]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
