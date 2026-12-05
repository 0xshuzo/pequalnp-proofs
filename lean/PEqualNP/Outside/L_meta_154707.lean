import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154707 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17654374426109603840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [9, 3]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
