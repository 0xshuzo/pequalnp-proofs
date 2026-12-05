import PEqualNP.Defs

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_169221 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool =>
        (12297641736783134720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.not, [5]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [10, 4]⟩], 11⟩
  refine ⟨C, ?_, by decide +kernel, ?_⟩
  · intro g hg
    simp [C] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · change ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (12297641736783134720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
    decide +kernel
