import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_145376 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689292523182489600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [5, 1]⟩, ⟨.or, [5, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 4]⟩, ⟨.and, [7, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
