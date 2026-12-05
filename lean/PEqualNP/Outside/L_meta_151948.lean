import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem PEqualNP.Outside.L_meta_151948 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (13835058059577065472 : ℕ).testBit
        (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨⟨[⟨.and, [1, 2]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [5]⟩,
    ⟨.or, [8, 7]⟩, ⟨.and, [4, 9]⟩], 10⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩
  · intro x
    have inputs : List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5] := rfl
    have index : tableIndex x = (if x 0 then 1 else 0) +
        ((if x 1 then 2 else 0) + ((if x 2 then 4 else 0) +
          ((if x 3 then 8 else 0) + ((if x 4 then 16 else 0) + (if x 5 then 32 else 0))))) := by
      simp only [tableIndex, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      rfl
    simp only [inputs, index]
    generalize x 0 = b0, x 1 = b1, x 2 = b2, x 3 = b3, x 4 = b4, x 5 = b5
    revert b0 b1 b2 b3 b4 b5
    decide
