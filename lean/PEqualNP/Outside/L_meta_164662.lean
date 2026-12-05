import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164662 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578605702282412032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [8, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
