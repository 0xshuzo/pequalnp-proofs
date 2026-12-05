import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_140821 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442240474082181120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.or, [2, 3]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [8, 5]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
