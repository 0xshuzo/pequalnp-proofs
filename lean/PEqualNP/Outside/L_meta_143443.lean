import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

theorem PEqualNP.Outside.L_meta_143443 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool =>
        (18369897887471434956 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨⟨[⟨.and, [2, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [6, 8]⟩], 9⟩,
    by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl <;> simp,
    by decide +kernel, by decide +kernel⟩
