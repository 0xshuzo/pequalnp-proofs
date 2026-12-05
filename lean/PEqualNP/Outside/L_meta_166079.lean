import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166079 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4919127336617508864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .and, inputs := [4, 1] },
        { op := .or, inputs := [6, 2] },
        { op := .and, inputs := [7, 1] },
        { op := .and, inputs := [8, 5] },
        { op := .not, inputs := [0] },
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