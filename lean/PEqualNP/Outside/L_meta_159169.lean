import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_159169 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446465914431013635 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.or, [1, 2]⟩, ⟨.or, [3, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [9, 8]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
