import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158510 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12254763053898465331 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.and, [0, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [6, 10]⟩, ⟨.not, [9]⟩, ⟨.or, [11, 12]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
