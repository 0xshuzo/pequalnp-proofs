import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

theorem PEqualNP.Outside.L_meta_142829 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool =>
        (18374403900635672816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨⟨[⟨.and, [1, 5]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [6, 8]⟩], 9⟩,
    by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl <;> simp,
    by decide +kernel, by decide +kernel⟩
