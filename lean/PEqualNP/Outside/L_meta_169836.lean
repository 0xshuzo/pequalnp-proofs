import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169836 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (868085385274589184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 5]⟩], 10⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
