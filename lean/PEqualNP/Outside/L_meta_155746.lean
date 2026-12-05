import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155746 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073703522211 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.or, [5, 2]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [9]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [10, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
