import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167667 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4291362760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.or, [0, 2]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [5]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [9, 8]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
