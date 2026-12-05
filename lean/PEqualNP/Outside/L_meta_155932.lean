import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

theorem PEqualNP.Outside.L_meta_155932 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool =>
        (9838263507979403212 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨⟨[⟨.or, [1, 3]⟩, ⟨.not, [5]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [9, 10]⟩], 12⟩,
    by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp,
    by decide +kernel, by decide +kernel⟩
