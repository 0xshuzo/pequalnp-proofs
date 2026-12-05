import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169986 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365740524912214271 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [8, 2]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 3]⟩, ⟨.not, [11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
