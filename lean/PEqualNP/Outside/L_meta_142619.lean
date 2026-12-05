import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142619 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395259573989616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.and, [5, 1]⟩, ⟨.not, [5]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [6, 8]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
