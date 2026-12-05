import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155977 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18408462927112175487 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.or, [4, 2]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [7, 1]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 3]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
