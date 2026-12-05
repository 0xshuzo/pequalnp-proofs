import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170895 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8613265715350763400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [0, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.not, [3]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [11, 12]⟩], 13⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
