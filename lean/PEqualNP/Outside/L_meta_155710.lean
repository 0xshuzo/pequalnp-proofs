import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155710 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11719108001334820863 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 0]⟩, ⟨.not, [5]⟩, ⟨.or, [9, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
