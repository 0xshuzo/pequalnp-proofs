import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166331 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395258896075980 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.and, [3, 2]⟩, ⟨.not, [4]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [10, 1]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
