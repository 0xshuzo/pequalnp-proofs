import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144410 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742978479521587 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [5, 4]⟩, ⟨.or, [5, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [8, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
