import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164462 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217074377404134399 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨⟨[⟨.and, [1, 3]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [8, 1]⟩, ⟨.not, [7]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 1]⟩, ⟨.or, [12, 11]⟩], 13⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
