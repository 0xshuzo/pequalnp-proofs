import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158175 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5787125525381775360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.or, [0, 2]⟩, ⟨.and, [0, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [9, 4]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
