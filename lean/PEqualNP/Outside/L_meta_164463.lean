import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164463 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085043207590152192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨⟨[⟨.or, [2, 0]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [10, 5]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [12, 6]⟩], 13⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
