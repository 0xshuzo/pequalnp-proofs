import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149120 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388772587940522 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [3, 1]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [4]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [7, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
