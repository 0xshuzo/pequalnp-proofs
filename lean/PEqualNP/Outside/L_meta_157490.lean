import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157490 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746994886258895530 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [1, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [5, 0]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 8]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
