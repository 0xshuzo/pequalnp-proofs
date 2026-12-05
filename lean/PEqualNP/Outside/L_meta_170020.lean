import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170020 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18430136796663840512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [10, 3]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
