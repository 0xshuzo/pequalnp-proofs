import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_159165 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085367506153046000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.or, [5, 3]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [9, 2]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 7]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
