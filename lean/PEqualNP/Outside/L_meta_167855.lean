import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167855 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4261477888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.or, [1, 0]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [9, 3]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
