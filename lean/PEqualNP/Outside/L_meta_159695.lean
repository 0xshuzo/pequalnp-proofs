import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_159695 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (279265898200573 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨({ gates := [
    { op := .not, inputs := [0] },
    { op := .or, inputs := [6, 1] },
    { op := .or, inputs := [6, 5] },
    { op := .and, inputs := [4, 8] },
    { op := .not, inputs := [9] },
    { op := .or, inputs := [7, 2] },
    { op := .and, inputs := [11, 10] }], output := 12 } :
    PEqualNP.CircuitLowerBounds.Circuit), ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
