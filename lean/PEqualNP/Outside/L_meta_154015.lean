import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154015 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12298955282380139178 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [4, 2]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [8]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [11, 0]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
