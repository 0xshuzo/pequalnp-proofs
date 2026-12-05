import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156089 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445336694530703358 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.not, [4]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [9, 3]⟩], 10⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
