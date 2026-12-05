import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166224 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432107378343149568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [1, 3]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [8, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
