import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169689 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152921500526628044 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [2, 3]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [9, 8]⟩], 10⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
