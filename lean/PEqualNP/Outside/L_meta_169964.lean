import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169964 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2522019089862361088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [3, 5]⟩, ⟨.not, [2]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [9, 6]⟩, ⟨.not, [1]⟩, ⟨.and, [11, 10]⟩], 12⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
