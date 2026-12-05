import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152694 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521953352876032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [0, 1]⟩, ⟨.not, [2]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [10, 4]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
