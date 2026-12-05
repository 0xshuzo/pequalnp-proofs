import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

theorem PEqualNP.Outside.L_meta_169851 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool =>
        (17216923606320991436 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨⟨[⟨.not, [5]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [11, 12]⟩], 13⟩,
    by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp,
    by decide +kernel, by decide +kernel⟩
