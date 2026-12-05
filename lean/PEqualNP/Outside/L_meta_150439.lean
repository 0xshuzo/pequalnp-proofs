import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150439 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12302633221789231786 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [4, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 0]⟩], 10⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
