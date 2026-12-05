import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158660 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395258765525120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [0, 3]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [1, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
