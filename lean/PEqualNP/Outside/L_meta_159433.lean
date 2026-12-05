import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_159433 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18440833007572658858 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [2, 1]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [10, 5]⟩, ⟨.or, [11, 0]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
