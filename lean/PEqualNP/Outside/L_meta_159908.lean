import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_159908 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18433233068652494595 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [1, 5]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [10, 11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
