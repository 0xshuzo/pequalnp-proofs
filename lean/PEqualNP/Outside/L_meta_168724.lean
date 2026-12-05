import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168724 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085048724257177598 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.not, [4]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [12, 10]⟩], 13⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
