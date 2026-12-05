import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155777 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13416410210037180928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨⟨[⟨.or, [4, 1]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [7, 1]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 6]⟩, ⟨.and, [10, 2]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [12, 11]⟩], 13⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
