import PEqualNP.Defs

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_153861 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool =>
        (18275886155761253792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [9, 10]⟩], 11⟩
  refine ⟨C, ?_, by decide +kernel, ?_⟩
  · intro g hg
    simp [C] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · change ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (18275886155761253792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
    decide +kernel
