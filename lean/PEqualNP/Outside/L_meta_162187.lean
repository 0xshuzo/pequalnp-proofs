import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem PEqualNP.Outside.L_meta_162187 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17316610316692419925 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let C : Circuit :=
    ⟨[⟨.not, [4]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [3, 2]⟩, ⟨.not, [0]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [7, 10]⟩], 11⟩
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Or.inr (Or.inr rfl), by decide⟩
    · exact ⟨Or.inr (Or.inl rfl), by decide⟩
    · exact ⟨Or.inl rfl, by decide⟩
    · exact ⟨Or.inr (Or.inr rfl), by decide⟩
    · exact ⟨Or.inr (Or.inl rfl), by decide⟩
    · exact ⟨Or.inl rfl, by decide⟩
  · exact (by decide +kernel : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (17316610316692419925 : ℕ).testBit (tableIndex x))
