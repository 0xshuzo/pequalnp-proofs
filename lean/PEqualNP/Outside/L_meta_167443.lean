import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167443 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18316982129435803186 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [2, 0]⟩, ⟨.not, [1]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [10, 9]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
