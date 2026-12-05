import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167974 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18376374298739736575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.not, [3]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [9, 10]⟩, ⟨.not, [11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
