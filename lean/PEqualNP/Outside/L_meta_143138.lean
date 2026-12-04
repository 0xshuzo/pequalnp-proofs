import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem PEqualNP.Outside.L_meta_143138 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10087935620014902271 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  let C : Circuit :=
    ⟨[⟨.or, [2, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [9, 8]⟩], 10⟩
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Or.inr (Or.inl rfl), by decide⟩
    · exact ⟨Or.inl rfl, by decide⟩
    · exact ⟨Or.inr (Or.inr rfl), by decide⟩
    · exact ⟨Or.inl rfl, by decide⟩
    · exact ⟨Or.inr (Or.inl rfl), by decide⟩
  · exact (by decide +kernel : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (10087935620014902271 : ℕ).testBit (tableIndex x))
