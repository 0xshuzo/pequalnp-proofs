import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168729 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14754017504472861696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [2, 3]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [5]⟩, ⟨.and, [2, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 7]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
