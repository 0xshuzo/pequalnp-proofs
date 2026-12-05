import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168456 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17940362863876700408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [11, 9]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
