import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150926 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689295831166353408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.not, [2]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [7, 5]⟩, ⟨.not, [1]⟩, ⟨.and, [8, 9]⟩], 10⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
