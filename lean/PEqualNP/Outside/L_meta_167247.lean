import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167247 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4554616096081395509 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [1, 2]⟩, ⟨.or, [3, 2]⟩, ⟨.not, [0]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [10, 9]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
