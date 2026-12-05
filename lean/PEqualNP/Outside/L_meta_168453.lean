import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168453 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574392469720170656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.and, [2, 1]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [9, 6]⟩, ⟨.and, [2, 10]⟩, ⟨.and, [11, 0]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
