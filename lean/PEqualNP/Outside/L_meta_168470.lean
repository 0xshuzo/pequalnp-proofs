import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168470 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3692726565429645589 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [3, 2]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [7]⟩, ⟨.not, [0]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [10, 8]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
