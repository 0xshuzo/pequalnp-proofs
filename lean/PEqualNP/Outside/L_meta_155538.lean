import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155538 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743051507334997 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.and, [5, 1]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [9, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [10, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
