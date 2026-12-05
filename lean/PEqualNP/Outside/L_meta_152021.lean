import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152021 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395474575052031 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨({ gates := [
    { op := .not, inputs := [1] },
    { op := .and, inputs := [6, 3] },
    { op := .or, inputs := [7, 4] },
    { op := .and, inputs := [1, 5] },
    { op := .not, inputs := [8] },
    { op := .or, inputs := [9, 10] }], output := 11 } :
    PEqualNP.CircuitLowerBounds.Circuit), ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
