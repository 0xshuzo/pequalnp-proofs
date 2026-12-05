import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155232 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6917336545997312240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.or, [4, 2]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [7, 2]⟩, ⟨.not, [8]⟩, ⟨.and, [6, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
