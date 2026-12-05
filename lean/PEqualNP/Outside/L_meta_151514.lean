import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem PEqualNP.Outside.L_meta_151514 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (252649247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  let C : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [2, 7]⟩,
    ⟨.or, [5, 8]⟩, ⟨.not, [9]⟩], 10⟩
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · have check (a b c d e f : Bool) :
        C.eval [a, b, c, d, e, f] = (252649247 : ℕ).testBit
          ((if a then 1 else 0) + ((if b then 2 else 0) + ((if c then 4 else 0) +
            ((if d then 8 else 0) + ((if e then 16 else 0) + (if f then 32 else 0)))))) := by
      cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide
    intro x
    simp only [tableIndex, Fin.sum_univ_succ, Fin.sum_univ_zero, List.ofFn_succ,
      List.ofFn_zero, Nat.add_zero]
    exact check (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
