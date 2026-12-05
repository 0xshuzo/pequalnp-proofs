import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170335 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446466996779286528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [1, 2]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 4]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
