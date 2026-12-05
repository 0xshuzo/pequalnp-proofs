import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157508 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442505185800548544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.or, [1, 4]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [8, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
