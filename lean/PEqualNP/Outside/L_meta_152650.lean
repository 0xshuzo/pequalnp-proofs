import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152650 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (922196462975864012 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [0, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [7, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [1, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
