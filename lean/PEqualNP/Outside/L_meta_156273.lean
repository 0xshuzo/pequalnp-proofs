import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156273 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (280378328416170 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [8, 0]⟩, ⟨.not, [4]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [11, 9]⟩], 12⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
