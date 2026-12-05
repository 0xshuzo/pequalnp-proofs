import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151078 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3674937296789975808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [3, 4]⟩, ⟨.not, [5]⟩, ⟨.not, [1]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [10, 3]⟩], 11⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
