import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168485 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (384213344641679360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [2, 5]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.not, [0]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [10, 4]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
