import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167036 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608424275885411532 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 8]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
