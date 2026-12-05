import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168555 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (144734432199324467 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .not, inputs := [1] },
        { op := .not, inputs := [1] },
        { op := .not, inputs := [2] },
        { op := .and, inputs := [6, 0] },
        { op := .not, inputs := [4] },
        { op := .and, inputs := [8, 9] },
        { op := .and, inputs := [10, 7] },
        { op := .or, inputs := [12, 11] }
      ]
      output := 13 }
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    revert x
    decide +kernel