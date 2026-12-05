import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167595 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085086039514511223 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.and, [1, 0]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [10, 9]⟩, ⟨.not, [11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
