import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150907 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395258967378120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [4, 3]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [10, 1]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
