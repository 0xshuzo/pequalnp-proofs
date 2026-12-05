import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167182 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18378925165700382720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨⟨[⟨.or, [5, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [12, 7]⟩], 13⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
