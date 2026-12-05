import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem PEqualNP.Outside.L_meta_167238 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070828344388 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let C : Circuit :=
    ⟨[⟨.and, [2, 3]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [1, 7]⟩, ⟨.not, [0]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [10, 5]⟩], 11⟩
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Or.inl rfl, by decide⟩
    · exact ⟨Or.inl rfl, by decide⟩
    · exact ⟨Or.inr (Or.inl rfl), by decide⟩
    · exact ⟨Or.inr (Or.inr rfl), by decide⟩
    · exact ⟨Or.inl rfl, by decide⟩
    · exact ⟨Or.inr (Or.inl rfl), by decide⟩
  · exact (by decide +kernel : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (18446744070828344388 : ℕ).testBit (tableIndex x))
