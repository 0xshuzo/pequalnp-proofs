import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155371 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18206079296156528640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.and, [5, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [11, 7]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
