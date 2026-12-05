import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem PEqualNP.Outside.L_meta_153038 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757432785528597162 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let C : Circuit :=
    ⟨[⟨.or, [5, 1]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [10, 11]⟩], 12⟩
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Or.inr (Or.inl rfl), by decide⟩
    · exact ⟨Or.inl rfl, by decide⟩
    · exact ⟨Or.inr (Or.inr rfl), by decide⟩
    · exact ⟨Or.inl rfl, by decide⟩
    · exact ⟨Or.inr (Or.inl rfl), by decide⟩
    · exact ⟨Or.inr (Or.inl rfl), by decide⟩
    · exact ⟨Or.inl rfl, by decide⟩
  · exact (by decide +kernel : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (14757432785528597162 : ℕ).testBit (tableIndex x))
