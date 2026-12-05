import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167296 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2863312815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.or, [2, 4]⟩, ⟨.not, [5]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [7, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
