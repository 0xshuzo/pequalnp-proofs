import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem PEqualNP.Outside.L_meta_164776 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281474976706800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  let C : Circuit :=
    ⟨[⟨.or, [4, 5]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [4, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [7, 9]⟩], 10⟩
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Or.inr (Or.inl rfl), by decide⟩
    · exact ⟨Or.inr (Or.inl rfl), by decide⟩
    · exact ⟨Or.inl rfl, by decide⟩
    · exact ⟨Or.inr (Or.inr rfl), by decide⟩
    · exact ⟨Or.inl rfl, by decide⟩
  · exact (by decide +kernel : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (281474976706800 : ℕ).testBit (tableIndex x))
