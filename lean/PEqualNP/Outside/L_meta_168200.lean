import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168200 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13455066836722778112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .and, inputs := [2, 1] },
        { op := .not, inputs := [6] },
        { op := .and, inputs := [7, 2] },
        { op := .or, inputs := [0, 8] },
        { op := .and, inputs := [5, 4] },
        { op := .and, inputs := [9, 10] }
      ]
      output := 11 }
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    revert x
    decide +kernel