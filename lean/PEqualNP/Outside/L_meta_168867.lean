import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168867 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709548788 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [5, 4]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [1]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [9]⟩, ⟨.or, [11, 10]⟩], 12⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
