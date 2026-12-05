import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150241 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9223372036854775807 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [1, 4]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [11, 6]⟩, ⟨.not, [12]⟩], 13⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
