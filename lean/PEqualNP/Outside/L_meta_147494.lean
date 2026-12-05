import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147494 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (792353158952124415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [3, 5]⟩, ⟨.and, [0, 4]⟩, ⟨.not, [2]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [6]⟩, ⟨.or, [9, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, fun x => ?_⟩
  have key : ∀ b0 b1 b2 b3 b4 b5 : Bool,
      (⟨[⟨.and, [3, 5]⟩, ⟨.and, [0, 4]⟩, ⟨.not, [2]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [6]⟩, ⟨.or, [9, 10]⟩], 11⟩ : PEqualNP.CircuitLowerBounds.Circuit).eval (List.ofFn ![b0, b1, b2, b3, b4, b5]) =
        (792353158952124415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex ![b0, b1, b2, b3, b4, b5]) := by
    decide +kernel
  have hx : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
    funext i; fin_cases i <;> rfl
  rw [hx]
  exact key _ _ _ _ _ _
