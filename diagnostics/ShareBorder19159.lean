import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_19159.SharedMatching
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
def signed : Circuit := ⟨[⟨.or,[7,5]⟩,⟨.or,[10,3]⟩,⟨.not,[13]⟩,⟨.and,[12,14]⟩,⟨.and,[9,1]⟩,⟨.and,[8,2]⟩,⟨.or,[16,17]⟩,⟨.or,[0,18]⟩,⟨.or,[11,19]⟩,⟨.or,[12,20]⟩,⟨.not,[21]⟩,⟨.or,[15,22]⟩],23⟩
theorem signedSpec : FanInTwo signed ∧ ReadsBack 12 signed ∧ signed.size=12 ∧ Represents (fun i j : Fin 6 => Nat.testBit 50993673666 (6*i.val+j.val)) signed := by
  refine ⟨by simp [FanInTwo,signed],?_,by decide,by decide +kernel⟩
  intro j hj
  have h : j < 12 := hj
  interval_cases j <;> decide
def positive : Circuit := ⟨[⟨.or,[1,9]⟩,⟨.or,[2,8]⟩,⟨.or,[3,7]⟩,⟨.or,[12,13]⟩,⟨.or,[15,0]⟩,⟨.and,[16,14]⟩,⟨.and,[12,13]⟩,⟨.or,[17,18]⟩,⟨.or,[15,14]⟩,⟨.and,[20,4]⟩,⟨.or,[20,4]⟩,⟨.and,[5,6]⟩,⟨.or,[5,6]⟩,⟨.or,[10,21]⟩,⟨.or,[11,22]⟩,⟨.or,[24,25]⟩,⟨.or,[23,26]⟩,⟨.and,[27,28]⟩,⟨.or,[19,29]⟩],30⟩
theorem positiveSpec : Monotone2 positive ∧ ReadsBack 12 positive ∧ positive.size=19 ∧ Represents (fun i j : Fin 6 => Nat.testBit 50993673666 (6*i.val+j.val)) positive := by
  refine ⟨by simp [Monotone2,positive],?_,by decide,by decide +kernel⟩
  intro j hj
  have h : j < 19 := hj
  interval_cases j <;> decide
end PEqualNP.Outside.L_meta_19159.SharedMatching
