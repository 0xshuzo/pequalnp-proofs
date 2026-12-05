import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156613 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16207013508446609642 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [2, 1]⟩, ⟨.not, [3]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [9, 8]⟩], 10⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
