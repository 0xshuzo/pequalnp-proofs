import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168079 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297848071307395072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.or, [1, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [9, 5]⟩, ⟨.not, [10]⟩, ⟨.not, [11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
