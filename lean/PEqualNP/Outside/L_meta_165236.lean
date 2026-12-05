import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

theorem PEqualNP.Outside.L_meta_165236 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool =>
        (720762860208171520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨⟨[⟨.and, [4, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [0, 10]⟩], 11⟩,
    by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp,
    by decide +kernel, by decide +kernel⟩
