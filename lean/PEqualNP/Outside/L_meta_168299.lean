import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

theorem PEqualNP.Outside.L_meta_168299 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool =>
        (3689362060421054463 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨⟨[⟨.or, [3, 4]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [8, 10]⟩, ⟨.not, [11]⟩], 12⟩,
    by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp,
    by decide +kernel, by decide +kernel⟩
