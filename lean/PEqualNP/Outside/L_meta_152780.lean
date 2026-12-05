import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152780 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1081724845353336831 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.not, [3]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [8, 5]⟩, ⟨.not, [9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
