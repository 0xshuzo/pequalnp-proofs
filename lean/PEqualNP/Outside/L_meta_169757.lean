import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169757 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13527330841447545770 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [2, 5]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [1]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 0]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
