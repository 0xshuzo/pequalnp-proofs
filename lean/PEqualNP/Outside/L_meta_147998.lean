import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147998 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073507438591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.not, [4]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.not, [1]⟩, ⟨.or, [8, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
