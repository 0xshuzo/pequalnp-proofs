import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166498 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3732638567517454080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [4, 1]⟩, ⟨.not, [6]⟩, ⟨.not, [3]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [10, 9]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
