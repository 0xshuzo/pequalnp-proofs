import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170057 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72057589748596565 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [8, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
