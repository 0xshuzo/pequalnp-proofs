import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154325 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889312910020231168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [0, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [7, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
