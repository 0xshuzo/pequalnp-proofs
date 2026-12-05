import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151975 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18376374255773810439 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [5, 1]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 3]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
