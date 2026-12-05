import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143655 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069414645760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [10, 9]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
