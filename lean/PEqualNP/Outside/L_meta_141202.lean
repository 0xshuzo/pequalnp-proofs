import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141202 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446479156084412175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [2, 4]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 2]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 7]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
