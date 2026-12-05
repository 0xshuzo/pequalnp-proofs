import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168581 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57170600473599 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.and, [3, 1]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.not, [10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
