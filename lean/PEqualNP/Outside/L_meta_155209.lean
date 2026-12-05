import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155209 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927600444396272635 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.and, [2, 1]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [1, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 7]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
