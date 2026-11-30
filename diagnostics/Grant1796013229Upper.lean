import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_69854 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8555584 (5 * i.val + j.val)) C := by
  let witness69854 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1,2]⟩,⟨.and, [6,10]⟩,⟨.and, [2,5]⟩,⟨.or, [5,7]⟩,⟨.and, [3,13]⟩,⟨.and, [4,8]⟩,⟨.or, [11,12]⟩,⟨.or, [14,15]⟩,⟨.or, [16,17]⟩], 18⟩
  refine ⟨witness69854, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness69854]
  · intro j hj i hi
    change j < 9 at hj
    interval_cases j <;>
      simp [PEqualNP.MetaComplexity.NestedCover.gateAt, witness69854] at hi <;> omega
