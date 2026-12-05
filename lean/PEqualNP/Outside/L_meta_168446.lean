import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168446 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521884633923576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.or, [2, 3]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [0, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [10, 1]⟩, ⟨.or, [11, 6]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
