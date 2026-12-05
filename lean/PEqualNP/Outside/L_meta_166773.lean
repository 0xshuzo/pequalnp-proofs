import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166773 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17169034599272065536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.and, [5, 4]⟩, ⟨.and, [3, 0]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [0]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [7, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
