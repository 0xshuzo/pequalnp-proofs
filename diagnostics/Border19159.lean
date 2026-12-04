import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_19159.FourMatching
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
def signed : Circuit := ⟨[⟨.and,[0,10]⟩,⟨.and,[1,9]⟩,⟨.and,[2,8]⟩,⟨.and,[3,7]⟩,⟨.or,[12,13]⟩,⟨.or,[14,15]⟩,⟨.or,[16,17]⟩,⟨.or,[11,18]⟩,⟨.not,[19]⟩,⟨.or,[5,20]⟩],21⟩
theorem signedSpec : FanInTwo signed ∧ ReadsBack 12 signed ∧ signed.size=10 ∧ Represents (fun i j : Fin 6 => Nat.testBit 68173542863 (6*i.val+j.val)) signed := by
  refine ⟨by simp [FanInTwo,signed],?_,by decide,by decide +kernel⟩
  intro j hj
  have h : j < 10 := hj
  interval_cases j <;> decide
def positive : Circuit := ⟨[⟨.or,[0,10]⟩,⟨.or,[1,9]⟩,⟨.or,[2,8]⟩,⟨.or,[3,7]⟩,⟨.or,[12,13]⟩,⟨.or,[14,15]⟩,⟨.and,[16,17]⟩,⟨.and,[12,13]⟩,⟨.and,[14,15]⟩,⟨.or,[19,20]⟩,⟨.or,[18,21]⟩,⟨.or,[16,17]⟩,⟨.and,[4,23]⟩,⟨.or,[22,24]⟩,⟨.or,[5,6]⟩,⟨.or,[25,26]⟩],27⟩
theorem positiveSpec : Monotone2 positive ∧ ReadsBack 12 positive ∧ positive.size=16 ∧ Represents (fun i j : Fin 6 => Nat.testBit 68173542863 (6*i.val+j.val)) positive := by
  refine ⟨by simp [Monotone2,positive],?_,by decide,by decide +kernel⟩
  intro j hj
  have h : j < 16 := hj
  interval_cases j <;> decide
end PEqualNP.Outside.L_meta_19159.FourMatching
