import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165207 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57421771439014092 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [4, 5]⟩, ⟨.not, [3]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [10, 1]⟩, ⟨.and, [11, 7]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
