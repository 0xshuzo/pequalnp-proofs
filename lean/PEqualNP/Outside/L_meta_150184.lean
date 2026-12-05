import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

theorem PEqualNP.Outside.L_meta_150184 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool =>
        (16140865879586832384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨⟨[⟨.and, [0, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [7, 10]⟩], 11⟩,
    by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp,
    by decide +kernel, by decide +kernel⟩
