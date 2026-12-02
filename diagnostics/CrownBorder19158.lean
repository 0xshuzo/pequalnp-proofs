import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_19158.Witness
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def positive : Circuit := ⟨[⟨.or,[0, 10]⟩,⟨.or,[1, 9]⟩,⟨.or,[2, 8]⟩,⟨.or,[3, 7]⟩,⟨.or,[12, 13]⟩,⟨.or,[14, 15]⟩,⟨.and,[16, 17]⟩,⟨.and,[12, 13]⟩,⟨.and,[14, 15]⟩,⟨.or,[19, 20]⟩,⟨.or,[18, 21]⟩,⟨.or,[7, 8]⟩,⟨.or,[9, 10]⟩,⟨.or,[23, 24]⟩,⟨.or,[5, 6]⟩,⟨.and,[4, 25]⟩,⟨.or,[22, 27]⟩,⟨.or,[26, 28]⟩],29⟩
theorem positiveSpec : Monotone2 positive ∧ ReadsBack 12 positive ∧ positive.size=18 ∧ Represents (fun i j : Fin 6 => Nat.testBit 68173542863 (6*i.val+j.val)) positive := by
  refine ⟨by simp [Monotone2,positive],?_,by decide,by decide +kernel⟩
  intro j hj
  have h : j < 18 := hj
  interval_cases j <;> decide

def signed : Circuit := ⟨[⟨.or,[7, 0]⟩,⟨.and,[12, 3]⟩,⟨.or,[8, 1]⟩,⟨.or,[9, 2]⟩,⟨.and,[15, 14]⟩,⟨.or,[13, 16]⟩,⟨.and,[10, 12]⟩,⟨.or,[17, 18]⟩,⟨.or,[11, 19]⟩,⟨.not,[20]⟩,⟨.or,[5, 21]⟩],22⟩
theorem signedSpec : FanInTwo signed ∧ ReadsBack 12 signed ∧ signed.size=11 ∧ Represents (fun i j : Fin 6 => Nat.testBit 68173542863 (6*i.val+j.val)) signed := by
  refine ⟨by simp [FanInTwo,signed],?_,by decide,by decide +kernel⟩
  intro j hj
  have h : j < 11 := hj
  interval_cases j <;> decide

end PEqualNP.Outside.L_meta_19158.Witness
