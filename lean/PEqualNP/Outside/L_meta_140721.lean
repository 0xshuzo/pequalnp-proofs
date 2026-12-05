import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_140721 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13871298511510749184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.and, [5, 0]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [8, 2]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
