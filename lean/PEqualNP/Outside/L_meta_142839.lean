import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142839 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744030759876085 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [5, 3]⟩, ⟨.not, [0]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [9, 2]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
