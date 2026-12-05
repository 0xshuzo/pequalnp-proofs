import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149925 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18230554798870950138 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [4, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [5, 0]⟩, ⟨.not, [3]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [10, 7]⟩], 11⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
