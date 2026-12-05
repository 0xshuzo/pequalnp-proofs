import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166354 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281473533913855 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [7, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [9, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
