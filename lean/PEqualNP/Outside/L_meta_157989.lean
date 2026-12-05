import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157989 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085042135608913920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨({
    gates := [
      { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [5, 0] },
      { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [4, 3] },
      { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 6] },
      { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [7, 8] }
    ],
    output := 9
  } : PEqualNP.CircuitLowerBounds.Circuit), ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp
  · intro x
    have hof : List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5] := by
      simp [List.ofFn_succ]
    have hidx : PEqualNP.MetaComplexity.tableIndex x =
        (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0) +
        (if x 3 then 8 else 0) + (if x 4 then 16 else 0) + (if x 5 then 32 else 0) := by
      simp [PEqualNP.MetaComplexity.tableIndex, Fin.sum_univ_six]
    dsimp only
    rw [hof, hidx]
    generalize x 0 = b0, x 1 = b1, x 2 = b2, x 3 = b3, x 4 = b4, x 5 = b5
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide
