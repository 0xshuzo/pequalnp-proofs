import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70172 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11768929 (5 * i.val + j.val)) C := by
  let witness70172 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0,2]⟩,⟨.or, [2,3]⟩,⟨.not, [10]⟩,⟨.and, [11,7]⟩,⟨.or, [13,5]⟩,⟨.and, [6,12]⟩,⟨.or, [14,15]⟩,⟨.and, [8,4]⟩,⟨.or, [16,17]⟩], 18⟩
  refine ⟨witness70172, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness70172]
  · intro j hj i hi
    change j < 9 at hj
    interval_cases j <;>
      simp [PEqualNP.MetaComplexity.NestedCover.gateAt, witness70172] at hi <;> omega
