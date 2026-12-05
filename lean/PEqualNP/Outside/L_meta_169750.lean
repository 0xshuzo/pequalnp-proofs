import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169750 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17221746283081826559 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.or, [4, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [3]⟩, ⟨.or, [8, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
