import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem PEqualNP.Outside.L_meta_150913 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966872299863859 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  let C : Circuit :=
    ⟨[⟨.and, [5, 2]⟩, ⟨.or, [4, 1]⟩, ⟨.or, [7, 6]⟩,
      ⟨.not, [8]⟩, ⟨.or, [9, 3]⟩], 10⟩
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    simp only [tableIndex, Fin.sum_univ_succ, Fin.sum_univ_zero]
    change C.eval [x 0, x 1, x 2, x 3, x 4, x 5] =
      (18374966872299863859 : ℕ).testBit
        ((if x 0 = true then 1 else 0) + ((if x 1 = true then 2 else 0) +
          ((if x 2 = true then 4 else 0) + ((if x 3 = true then 8 else 0) +
            ((if x 4 = true then 16 else 0) + (if x 5 = true then 32 else 0))))))
    generalize x 0 = b₀, x 1 = b₁, x 2 = b₂, x 3 = b₃, x 4 = b₄, x 5 = b₅
    cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> cases b₅ <;> rfl
