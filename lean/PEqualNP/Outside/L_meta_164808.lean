import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164808 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689292520066580480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 4]⟩], 11⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
