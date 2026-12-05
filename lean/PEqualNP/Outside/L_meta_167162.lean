import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

theorem PEqualNP.Outside.L_meta_167162 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool =>
        (3722844848084956159 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨⟨[⟨.or, [0, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [8, 10]⟩, ⟨.not, [11]⟩], 12⟩,
    by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp,
    by decide +kernel, by decide +kernel⟩
