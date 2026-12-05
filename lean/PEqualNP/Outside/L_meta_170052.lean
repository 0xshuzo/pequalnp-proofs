import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170052 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18394107449894633301 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 0]⟩, ⟨.not, [8]⟩, ⟨.or, [3, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
