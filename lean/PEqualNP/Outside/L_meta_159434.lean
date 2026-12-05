import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem PEqualNP.Outside.L_meta_159434 :
    HasCircuitSize 6 (fun x : Fin 6 → Bool => (9007201949581312 : ℕ).testBit (tableIndex x)) 8 := by
  let C : Circuit :=
    ⟨[⟨.or, [3, 1]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [8, 7]⟩,
      ⟨.and, [4, 0]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [12, 2]⟩], 13⟩
  refine ⟨C, ?_, ?_, ?_⟩
  · intro g hg
    change g ∈ C.gates at hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact le_rfl
  · intro x
    have inputs : List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5] := by
      simp only [List.ofFn_succ, List.ofFn_zero]
      rfl
    have index : tableIndex x =
        (if x 0 then 1 else 0) + ((if x 1 then 2 else 0) + ((if x 2 then 4 else 0) +
        ((if x 3 then 8 else 0) + ((if x 4 then 16 else 0) + (if x 5 then 32 else 0))))) := by
      simp only [tableIndex, Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero]
      rfl
    change C.eval (List.ofFn x) = (9007201949581312 : ℕ).testBit (tableIndex x)
    rw [inputs, index]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> cases x 4 <;> cases x 5 <;> rfl
