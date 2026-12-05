import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156515 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (864704322728888320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.or, [5, 0]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [2]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [9, 1]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
