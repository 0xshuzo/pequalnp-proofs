import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_140820 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889171897666519104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [2, 1]⟩, ⟨.and, [8, 7]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
