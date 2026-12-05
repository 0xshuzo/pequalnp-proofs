import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167194 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (578723590351489546 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨⟨[⟨.and, [4, 5]⟩, ⟨.not, [6]⟩, ⟨.not, [0]⟩, ⟨.or, [1, 7]⟩, ⟨.not, [2]⟩, ⟨.not, [8]⟩, ⟨.and, [11, 10]⟩, ⟨.and, [9, 12]⟩], 13⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
