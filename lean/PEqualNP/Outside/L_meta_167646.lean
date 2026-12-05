import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167646 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71833074605817600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [4, 1]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [8, 3]⟩, ⟨.not, [9]⟩, ⟨.and, [11, 10]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
