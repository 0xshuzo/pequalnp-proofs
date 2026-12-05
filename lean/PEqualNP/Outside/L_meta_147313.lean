import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147313 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5791436016122286175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [2, 0]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
