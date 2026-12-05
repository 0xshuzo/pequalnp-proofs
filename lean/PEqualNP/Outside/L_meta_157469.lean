import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157469 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18230567980125637836 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.or, [3, 4]⟩, ⟨.or, [5, 4]⟩, ⟨.not, [3]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [10, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
