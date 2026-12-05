import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_171388 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446740762121336052 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [2, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
