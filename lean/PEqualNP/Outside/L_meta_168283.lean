import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168283 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12898365410885251840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [0, 4]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [1]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [9, 3]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
