import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150250 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148820870528106240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.and, [6, 4]⟩, ⟨.not, [5]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [9, 7]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
