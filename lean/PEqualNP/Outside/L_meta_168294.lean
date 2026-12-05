import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168294 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18139368707891903419 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [7, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
