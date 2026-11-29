import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_69904 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8657985 (5 * i.val + j.val)) C := by
  let witness69904 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0,5]⟩,⟨.and, [1,6]⟩,⟨.or, [5,6]⟩,⟨.or, [12,7]⟩,⟨.and, [2,13]⟩,⟨.or, [3,4]⟩,⟨.and, [15,8]⟩,⟨.or, [10,11]⟩,⟨.or, [14,16]⟩,⟨.or, [17,18]⟩], 19⟩
  refine ⟨witness69904, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness69904]
  · intro j hj i hi
    change j < 10 at hj
    interval_cases j <;>
      simp [PEqualNP.MetaComplexity.NestedCover.gateAt, witness69904] at hi <;> omega
