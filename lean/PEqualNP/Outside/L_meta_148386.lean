import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem PEqualNP.Outside.L_meta_148386 :
    HasCircuitSize 6
      (fun x : Fin 6 → Bool => (18446744072783200255 : ℕ).testBit (tableIndex x)) 5 := by
  let C : Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [4]⟩,
    ⟨.or, [7, 5]⟩, ⟨.or, [8, 9]⟩], 10⟩
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    simp only [List.ofFn_succ, List.ofFn_zero, tableIndex, Fin.sum_univ_succ,
      Fin.sum_univ_zero, Nat.add_zero]
    change C.eval [x 0, x 1, x 2, x 3, x 4, x 5] =
      (18446744072783200255 : ℕ).testBit
        ((if x 0 = true then 1 else 0) +
          ((if x 1 = true then 2 else 0) +
            ((if x 2 = true then 4 else 0) +
              ((if x 3 = true then 8 else 0) +
                ((if x 4 = true then 16 else 0) + (if x 5 = true then 32 else 0))))))
    generalize x 0 = b0, x 1 = b1, x 2 = b2, x 3 = b3, x 4 = b4, x 5 = b5
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl
