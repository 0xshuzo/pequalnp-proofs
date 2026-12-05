import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143709 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446463676769566970 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.or, [0, 4]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [3]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 4]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
