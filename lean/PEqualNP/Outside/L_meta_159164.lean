import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_159164 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (47851476187480098 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.not, [5]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [9, 3]⟩, ⟨.not, [10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
