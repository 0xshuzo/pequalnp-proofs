import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146643 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8499829571154083839 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [1, 3]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [2]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.and, [0, 10]⟩, ⟨.not, [11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
