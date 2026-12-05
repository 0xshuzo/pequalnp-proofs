import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158522 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217017207296560140 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [4, 1]⟩, ⟨.and, [1, 5]⟩, ⟨.not, [2]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [7]⟩, ⟨.and, [10, 9]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
