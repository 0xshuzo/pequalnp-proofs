import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168679 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9867537350239750384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .and, inputs := [0, 1] },
        { op := .not, inputs := [3] },
        { op := .and, inputs := [6, 3] },
        { op := .and, inputs := [7, 2] },
        { op := .or, inputs := [8, 9] }
      ]
      output := 10 }
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    revert x
    decide +kernel