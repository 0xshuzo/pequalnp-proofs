import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

theorem PEqualNP.Outside.L_meta_143331 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool =>
        (12295014589587824800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨⟨[⟨.and, [3, 5]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [7, 8]⟩], 9⟩,
    by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl <;> simp,
    by decide +kernel, by decide +kernel⟩
