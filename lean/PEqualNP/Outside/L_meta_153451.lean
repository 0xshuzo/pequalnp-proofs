import PEqualNP.Defs

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_153451 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool =>
        (18446744073709486062 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [3, 9]⟩], 10⟩
  refine ⟨C, ?_, by decide +kernel, ?_⟩
  · intro g hg
    simp [C] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · change ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (18446744073709486062 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
    decide +kernel
