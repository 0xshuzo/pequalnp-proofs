import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165394 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (868346988987219196 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .or, inputs := [0, 5] },
        { op := .and, inputs := [4, 6] },
        { op := .and, inputs := [7, 2] },
        { op := .or, inputs := [2, 1] },
        { op := .not, inputs := [8] },
        { op := .and, inputs := [10, 9] }
      ]
      output := 11 }
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    revert x
    decide +kernel