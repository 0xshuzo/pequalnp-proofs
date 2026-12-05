import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147048 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743592673214463 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [2, 3]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [10, 11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
