import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170047 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829675676135150 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [11, 0]⟩], 12⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
