import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem PEqualNP.Outside.L_meta_148412 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16204198715730227440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let C : Circuit :=
    ⟨[⟨.and, [3, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [2, 10]⟩], 11⟩
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Or.inl rfl, by decide⟩
    · exact ⟨Or.inr (Or.inl rfl), by decide⟩
    · exact ⟨Or.inr (Or.inr rfl), by decide⟩
    · exact ⟨Or.inr (Or.inl rfl), by decide⟩
    · exact ⟨Or.inr (Or.inl rfl), by decide⟩
    · exact ⟨Or.inl rfl, by decide⟩
  · exact (by decide +kernel : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (16204198715730227440 : ℕ).testBit (tableIndex x))
