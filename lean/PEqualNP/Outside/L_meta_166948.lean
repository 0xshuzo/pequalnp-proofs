import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166948 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229723550951866383 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨⟨[⟨.or, [2, 1]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [5, 2]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [7, 10]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 7]⟩], 13⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
