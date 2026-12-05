import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158397 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15996748489031619071 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.or, [0, 1]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
