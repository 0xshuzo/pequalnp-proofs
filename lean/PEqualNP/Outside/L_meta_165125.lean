import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165125 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (505255309959431943 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [3]⟩, ⟨.and, [4, 1]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [7, 10]⟩, ⟨.not, [11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
