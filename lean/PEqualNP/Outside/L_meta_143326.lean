import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143326 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71776119074586624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.not, [3]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [6, 8]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
