import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_140029 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073625336056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [8, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
