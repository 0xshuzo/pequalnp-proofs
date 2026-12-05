import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166826 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4919131752921825280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.and, [2, 4]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [0]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [10, 1]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
