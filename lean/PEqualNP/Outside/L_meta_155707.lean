import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

theorem PEqualNP.Outside.L_meta_155707 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool =>
        (18446744072846084232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨⟨[⟨.and, [0, 1]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [1, 7]⟩, ⟨.not, [0]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [5, 10]⟩], 12⟩,
    by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp,
    by decide +kernel, by decide +kernel⟩
