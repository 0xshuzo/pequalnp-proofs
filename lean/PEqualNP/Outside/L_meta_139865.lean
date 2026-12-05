import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139865 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9871759537017454592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.not, [3]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [5, 8]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
