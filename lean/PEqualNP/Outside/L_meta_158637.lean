import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158637 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374702976624246528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.or, [1, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [9, 3]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
