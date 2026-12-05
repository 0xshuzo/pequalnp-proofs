import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149948 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2449995584979861503 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [4, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [3, 9]⟩, ⟨.not, [5]⟩, ⟨.or, [11, 10]⟩], 12⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
