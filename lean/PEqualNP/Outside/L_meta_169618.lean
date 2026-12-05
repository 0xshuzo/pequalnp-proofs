import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169618 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229782938247304469 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨⟨[⟨.not, [2]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [10, 1]⟩, ⟨.or, [11, 0]⟩, ⟨.not, [12]⟩], 13⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel

