import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156409 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (21480407125 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [2, 4]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [8, 3]⟩, ⟨.not, [9]⟩], 10⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
