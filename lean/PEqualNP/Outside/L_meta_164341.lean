import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

theorem PEqualNP.Outside.L_meta_164341 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool =>
        (18446740761228607488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨⟨[⟨.or, [2, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [9, 12]⟩], 13⟩,
    by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp,
    by decide +kernel, by decide +kernel⟩
