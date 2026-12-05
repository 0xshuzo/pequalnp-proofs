import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167847 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3472540227106566384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.and, [5, 4]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [8, 4]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 2]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
