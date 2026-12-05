import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149963 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4611474910047338495 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [5, 0]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [8, 2]⟩, ⟨.not, [9]⟩], 10⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
