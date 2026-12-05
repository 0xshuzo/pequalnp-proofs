import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155359 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (175923202682880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [3, 2]⟩, ⟨.not, [9]⟩, ⟨.and, [11, 10]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
