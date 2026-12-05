import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem PEqualNP.Outside.L_meta_159173 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216709467558513162 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let C : Circuit :=
    ⟨[⟨.or, [0, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [2]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [9, 0]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [11, 6]⟩], 12⟩
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Or.inr (Or.inl rfl), by decide⟩
    · exact ⟨Or.inr (Or.inl rfl), by decide⟩
    · exact ⟨Or.inr (Or.inr rfl), by decide⟩
    · exact ⟨Or.inl rfl, by decide⟩
    · exact ⟨Or.inl rfl, by decide⟩
    · exact ⟨Or.inr (Or.inl rfl), by decide⟩
    · exact ⟨Or.inl rfl, by decide⟩
  · exact (by decide +kernel : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (17216709467558513162 : ℕ).testBit (tableIndex x))
