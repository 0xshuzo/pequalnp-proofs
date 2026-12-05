import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem PEqualNP.Outside.L_meta_144976 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374123529718202368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  let C : Circuit :=
    ⟨[⟨.and, [4, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [6, 8]⟩], 9⟩
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact ⟨Or.inl rfl, by decide⟩
    · exact ⟨Or.inr (Or.inl rfl), by decide⟩
    · exact ⟨Or.inr (Or.inl rfl), by decide⟩
    · exact ⟨Or.inl rfl, by decide⟩
  · exact (by decide +kernel : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (18374123529718202368 : ℕ).testBit (tableIndex x))
