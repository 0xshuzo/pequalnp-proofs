import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169149 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072902139871 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [4, 3]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [5, 1]⟩, ⟨.not, [7]⟩, ⟨.not, [2]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [10, 11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
