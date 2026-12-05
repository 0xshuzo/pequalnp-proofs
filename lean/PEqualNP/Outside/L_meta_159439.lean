import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_159439 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699749187730276352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [9, 4]⟩, ⟨.and, [10, 3]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
