import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147884 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462603027756855 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.or, [0, 2]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 4]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
