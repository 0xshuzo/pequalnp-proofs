import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150950 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (876173393919 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [9, 10]⟩, ⟨.not, [11]⟩], 12⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
