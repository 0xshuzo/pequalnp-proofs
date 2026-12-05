import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170133 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3676063192402100223 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .not, inputs := [3] },
        { op := .and, inputs := [6, 2] },
        { op := .or, inputs := [7, 1] },
        { op := .not, inputs := [4] },
        { op := .not, inputs := [8] },
        { op := .or, inputs := [10, 9] }
      ]
      output := 11 }
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    revert x
    decide +kernel