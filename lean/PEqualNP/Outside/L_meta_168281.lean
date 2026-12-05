import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168281 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (23360327128383 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [2, 1]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [9, 4]⟩, ⟨.not, [10]⟩], 11⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
