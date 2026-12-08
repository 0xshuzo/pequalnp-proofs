import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_71870 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20559174 (5 * i.val + j.val)) C := by
  let witness71870 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3,4]⟩,⟨.or, [7,8]⟩,⟨.not, [11]⟩,⟨.and, [10,12]⟩,⟨.or, [5,11]⟩,⟨.and, [2,14]⟩,⟨.or, [6,7]⟩,⟨.and, [0,16]⟩,⟨.or, [6,8]⟩,⟨.and, [1,18]⟩,⟨.or, [13,15]⟩,⟨.or, [17,19]⟩,⟨.or, [20,21]⟩], 22⟩
  refine ⟨witness71870, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness71870]
  · intro j hj i hi
    change j < 13 at hj
    interval_cases j <;>
      simp [PEqualNP.MetaComplexity.NestedCover.gateAt, witness71870] at hi <;> omega
