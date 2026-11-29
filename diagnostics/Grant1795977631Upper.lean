import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_69873 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8621152 (5 * i.val + j.val)) C := by
  let witness69873 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0,8]⟩,⟨.or, [3,8]⟩,⟨.or, [7,4]⟩,⟨.or, [10,9]⟩,⟨.and, [11,12]⟩,⟨.or, [13,12]⟩,⟨.not, [15]⟩,⟨.or, [16,14]⟩], 17⟩
  refine ⟨witness69873, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness69873]
  · intro j hj i hi
    change j < 8 at hj
    interval_cases j <;>
      simp [PEqualNP.MetaComplexity.NestedCover.gateAt, witness69873] at hi <;> omega
