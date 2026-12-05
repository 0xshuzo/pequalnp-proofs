import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165439 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446683360051855360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.or, [0, 4]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [9, 5]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
