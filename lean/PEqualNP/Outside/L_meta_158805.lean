import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158805 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361711902239493132 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.and, [0, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 5]⟩, ⟨.not, [2]⟩, ⟨.and, [9, 7]⟩, ⟨.and, [8, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
