import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem PEqualNP.Outside.L_meta_142668 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072275623936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  let C : Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [8, 5]⟩], 9⟩
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact ⟨Or.inr (Or.inl rfl), by decide⟩
    · exact ⟨Or.inl rfl, by decide⟩
    · exact ⟨Or.inl rfl, by decide⟩
    · exact ⟨Or.inr (Or.inl rfl), by decide⟩
  · exact (by decide +kernel : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (18446744072275623936 : ℕ).testBit (tableIndex x))
