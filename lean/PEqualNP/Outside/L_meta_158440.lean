import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158440 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6124988953138316288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [7, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
