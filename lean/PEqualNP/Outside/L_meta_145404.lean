import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_145404 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073456907251 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.or, [1, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [9, 7]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
