import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157823 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12614317638386974720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [3, 4]⟩, ⟨.and, [6, 0]⟩, ⟨.not, [2]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [9, 5]⟩], 10⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
