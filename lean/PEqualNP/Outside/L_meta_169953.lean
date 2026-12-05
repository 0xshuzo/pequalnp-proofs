import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169953 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574251045306511408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [1, 5]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [10, 2]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
