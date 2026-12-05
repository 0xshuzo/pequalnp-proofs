import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156637 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11719205134748809978 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .and, inputs := [4, 1] },
        { op := .not, inputs := [0] },
        { op := .or, inputs := [6, 7] },
        { op := .not, inputs := [8] },
        { op := .or, inputs := [2, 9] },
        { op := .and, inputs := [4, 7] },
        { op := .not, inputs := [11] },
        { op := .and, inputs := [12, 10] }
      ]
      output := 13 }
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    revert x
    decide +kernel