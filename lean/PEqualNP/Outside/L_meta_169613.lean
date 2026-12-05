import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169613 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446725161536891528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [0, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [9, 8]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
