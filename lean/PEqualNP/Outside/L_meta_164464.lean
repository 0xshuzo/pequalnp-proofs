import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164464 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361700864139854338 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [1, 5]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [7, 2]⟩, ⟨.not, [8]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [9, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
