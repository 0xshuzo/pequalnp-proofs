import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem PEqualNP.Outside.L_meta_158813 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641481138925816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let C : Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [0, 7]⟩,
    ⟨.and, [8, 0]⟩, ⟨.not, [5]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [11, 2]⟩], 12⟩
  refine ⟨C, ?_, by decide, ?_⟩
  · simp [FanInTwo, C]
  · have h : ∀ x : Fin 6 → Bool,
        C.eval (List.ofFn x) = (17361641481138925816 : ℕ).testBit (tableIndex x) := by
      dsimp only [C]
      decide
    exact h
