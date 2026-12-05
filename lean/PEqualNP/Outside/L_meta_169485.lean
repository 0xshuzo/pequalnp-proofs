import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169485 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069430378495 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.not, [3]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [4]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [9, 5]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
