import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168765 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374892165655429119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [4, 0]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [7, 10]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 7]⟩], 13⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
