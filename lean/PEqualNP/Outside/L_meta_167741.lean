import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167741 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17339134177464875690 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.not, [4]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [9, 8]⟩], 10⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
