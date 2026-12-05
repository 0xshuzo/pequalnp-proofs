import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150062 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446649519919639040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [2, 5]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [9, 7]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
