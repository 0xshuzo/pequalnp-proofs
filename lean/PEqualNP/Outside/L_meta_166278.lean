import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166278 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967370516070399 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.and, [5, 0]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [7, 4]⟩, ⟨.not, [3]⟩, ⟨.and, [9, 8]⟩, ⟨.not, [10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
