import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166633 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (178120883741184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [9, 0]⟩, ⟨.not, [4]⟩, ⟨.and, [11, 10]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
