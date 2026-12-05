import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158358 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446181115165540341 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [2, 3]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [5, 1]⟩, ⟨.not, [0]⟩, ⟨.or, [10, 8]⟩, ⟨.or, [11, 9]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
