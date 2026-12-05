import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157916 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388337937206408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.or, [0, 3]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [8, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
