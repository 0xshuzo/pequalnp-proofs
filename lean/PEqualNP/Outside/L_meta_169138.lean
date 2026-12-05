import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169138 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (508641840267726607 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .and, inputs := [0, 3] },
        { op := .and, inputs := [6, 4] },
        { op := .and, inputs := [7, 5] },
        { op := .or, inputs := [8, 2] },
        { op := .and, inputs := [1, 9] },
        { op := .or, inputs := [2, 10] },
        { op := .not, inputs := [11] }
      ]
      output := 12 }
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    revert x
    decide +kernel