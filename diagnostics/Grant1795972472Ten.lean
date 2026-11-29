import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70047 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706689 (5 * i.val + j.val)) C := by
  let witness70047 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0,2]⟩,⟨.or, [10,4]⟩,⟨.and, [11,5]⟩,⟨.or, [6,7]⟩,⟨.or, [1,2]⟩,⟨.and, [13,14]⟩,⟨.or, [3,4]⟩,⟨.and, [16,8]⟩,⟨.or, [12,15]⟩,⟨.or, [17,18]⟩], 19⟩
  refine ⟨witness70047, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness70047]
  · intro j hj i hi
    change j < 10 at hj
    interval_cases j <;>
      simp [PEqualNP.MetaComplexity.NestedCover.gateAt, witness70047] at hi <;> omega
