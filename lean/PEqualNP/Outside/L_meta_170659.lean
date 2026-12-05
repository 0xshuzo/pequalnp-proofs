import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170659 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709548528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [9, 5]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
