import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168084 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462603018829824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .and, inputs := [0, 1] },
        { op := .not, inputs := [6] },
        { op := .or, inputs := [7, 3] },
        { op := .or, inputs := [8, 5] },
        { op := .or, inputs := [7, 9] },
        { op := .and, inputs := [10, 4] }
      ]
      output := 11 }
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    revert x
    decide +kernel