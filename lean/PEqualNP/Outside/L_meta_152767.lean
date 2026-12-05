import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152767 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11795951840954393523 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [0, 2]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [1, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [6, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
