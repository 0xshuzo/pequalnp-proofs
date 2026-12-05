import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139350 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (824633721024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.or, [3, 4]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [7, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
