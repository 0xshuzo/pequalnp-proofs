import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168304 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070846275037 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [4]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [0]⟩, ⟨.or, [8, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
