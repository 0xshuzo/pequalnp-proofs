import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168907 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072132534784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [9, 5]⟩], 10⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
