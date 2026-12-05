import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155229 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12153139519149350912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨⟨[⟨.not, [4]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [11, 0]⟩, ⟨.or, [10, 12]⟩], 13⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
