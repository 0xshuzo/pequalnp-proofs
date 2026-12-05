import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170164 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6269106338811346944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .or, inputs := [2, 1] },
        { op := .and, inputs := [0, 6] },
        { op := .not, inputs := [7] },
        { op := .and, inputs := [8, 3] },
        { op := .and, inputs := [9, 5] },
        { op := .and, inputs := [10, 3] }
      ]
      output := 11 }
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    revert x
    decide +kernel