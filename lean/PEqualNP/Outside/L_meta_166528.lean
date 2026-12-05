import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166528 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17587975294975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.or, [5, 2]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [10, 9]⟩, ⟨.not, [11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
