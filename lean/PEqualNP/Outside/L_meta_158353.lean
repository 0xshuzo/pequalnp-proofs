import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem PEqualNP.Outside.L_meta_158353 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835207592084801536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let C : Circuit :=
    ⟨[⟨.not, [4]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [4, 0]⟩,
      ⟨.and, [8, 9]⟩, ⟨.and, [1, 10]⟩, ⟨.and, [11, 3]⟩], 12⟩
  refine ⟨C, ?_, by decide, ?_⟩
  · simp [C, FanInTwo]
  · intro x
    have hIndex : tableIndex x =
        (if x 0 then 1 else 0) + ((if x 1 then 2 else 0) + ((if x 2 then 4 else 0) +
          ((if x 3 then 8 else 0) + ((if x 4 then 16 else 0) + (if x 5 then 32 else 0))))) := by
      simp only [tableIndex, Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero]
      rfl
    change C.eval [x 0, x 1, x 2, x 3, x 4, x 5] =
      (13835207592084801536 : ℕ).testBit (tableIndex x)
    rw [hIndex]
    generalize x 0 = b0, x 1 = b1, x 2 = b2, x 3 = b3, x 4 = b4, x 5 = b5
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl
