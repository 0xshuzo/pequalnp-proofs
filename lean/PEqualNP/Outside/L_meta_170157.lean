import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170157 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1501198460868095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨⟨[⟨.or, [2, 3]⟩, ⟨.or, [4, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [9, 10]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 8]⟩], 13⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
