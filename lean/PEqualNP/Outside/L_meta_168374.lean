import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168374 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689292520618918092 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [3, 5]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [4, 1]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [10, 11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
