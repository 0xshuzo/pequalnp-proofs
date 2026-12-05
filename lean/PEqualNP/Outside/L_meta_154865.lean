import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem PEqualNP.Outside.L_meta_154865 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578660891753185280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let C : Circuit :=
    ⟨[⟨.or, [4, 0]⟩, ⟨.not, [1]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [10, 5]⟩], 11⟩
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Or.inr (Or.inl rfl), by decide⟩
    · exact ⟨Or.inr (Or.inr rfl), by decide⟩
    · exact ⟨Or.inl rfl, by decide⟩
    · exact ⟨Or.inl rfl, by decide⟩
    · exact ⟨Or.inr (Or.inl rfl), by decide⟩
    · exact ⟨Or.inl rfl, by decide⟩
  · exact (by decide +kernel : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (17578660891753185280 : ℕ).testBit (tableIndex x))
