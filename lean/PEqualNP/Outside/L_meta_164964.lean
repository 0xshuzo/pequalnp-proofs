import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164964 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17868019377429234756 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [1, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [5, 2]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [10, 9]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
