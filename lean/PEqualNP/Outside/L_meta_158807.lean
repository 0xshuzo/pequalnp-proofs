import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158807 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070555435008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.and, [3, 1]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [10, 5]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
