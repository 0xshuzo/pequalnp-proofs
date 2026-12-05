import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155515 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (289642170556940293 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.not, [5]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [2, 0]⟩, ⟨.or, [9, 10]⟩, ⟨.not, [11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
