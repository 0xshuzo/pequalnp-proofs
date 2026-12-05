import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165683 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757183328088755212 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [3, 5]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [7, 1]⟩, ⟨.not, [2]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 1]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
