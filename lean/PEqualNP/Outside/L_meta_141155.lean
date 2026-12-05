import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141155 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069583076090 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [4, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 5]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
