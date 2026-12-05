import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169251 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14355445718887082 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [1, 3]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [5, 0]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 9]⟩], 10⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
