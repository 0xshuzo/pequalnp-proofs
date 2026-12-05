import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

theorem PEqualNP.Outside.L_meta_144484 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool =>
        (13527593556008217258 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨⟨[⟨.not, [1]⟩, ⟨.not, [1]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [0, 8]⟩], 9⟩,
    by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl <;> simp,
    by decide +kernel, by decide +kernel⟩
