import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166897 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446741866096361471 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [1, 2]⟩, ⟨.not, [0]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [5]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [6, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
