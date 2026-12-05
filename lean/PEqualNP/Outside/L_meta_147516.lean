import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147516 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14753792382701666304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [1, 2]⟩, ⟨.and, [1, 4]⟩, ⟨.not, [5]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [7, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, fun x => ?_⟩
  have key : ∀ b0 b1 b2 b3 b4 b5 : Bool,
      (⟨[⟨.and, [1, 2]⟩, ⟨.and, [1, 4]⟩, ⟨.not, [5]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [7, 10]⟩], 11⟩ : PEqualNP.CircuitLowerBounds.Circuit).eval (List.ofFn ![b0, b1, b2, b3, b4, b5]) =
        (14753792382701666304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex ![b0, b1, b2, b3, b4, b5]) := by
    decide +kernel
  have hx : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
    funext i; fin_cases i <;> rfl
  rw [hx]
  exact key _ _ _ _ _ _
