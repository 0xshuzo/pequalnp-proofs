import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168548 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5835065303241871600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [3, 0]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [10, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [12, 11]⟩], 13⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
