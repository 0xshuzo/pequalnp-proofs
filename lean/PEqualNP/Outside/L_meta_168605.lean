import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem PEqualNP.Outside.L_meta_168605 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14636286475501312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  let C : Circuit :=
    ⟨[⟨.and, [2, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [11, 4]⟩, ⟨.and, [12, 10]⟩], 13⟩
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Or.inl rfl, by decide⟩
    · exact ⟨Or.inr (Or.inl rfl), by decide⟩
    · exact ⟨Or.inl rfl, by decide⟩
    · exact ⟨Or.inl rfl, by decide⟩
    · exact ⟨Or.inr (Or.inr rfl), by decide⟩
    · exact ⟨Or.inr (Or.inl rfl), by decide⟩
    · exact ⟨Or.inr (Or.inl rfl), by decide⟩
    · exact ⟨Or.inl rfl, by decide⟩
  · exact (by decide +kernel : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (14636286475501312 : ℕ).testBit (tableIndex x))
