import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_145720 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987215727211839487 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [5, 4]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [7, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 8]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
